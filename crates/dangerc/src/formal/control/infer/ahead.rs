//! Asks the questions that a check of the claims is about to ask, several at a time.
//!
//! What comes of them is only that their answers are kept. The check itself then goes through the
//! same questions in its own order, charges the same work and decides alone, so no outcome depends
//! on what was asked here or on whether it was asked in time.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::super::saved::trail;
use super::super::steps::System;
use super::super::term::Set;
use super::super::solver::{Halt, Meter, Solver, Verdict};
use super::ask::{Question, LAST_WAVE};
use super::{Case, Kind, Say, Search, Site};

/// The most questions at a time.
const MOST: usize = 8;

/// The claims to check in one case: those that share hypotheses together, any other by itself.
struct Errand {
    place: usize,
    goals: Vec<usize>,
    /// See [`super::ask::Lessons`].
    wave: usize,
}

/// Of each claim that was shown by itself, by the place of the step and of the claim: what it rests on, and the work.
pub(super) type Shown = BTreeMap<(usize, usize), (Vec<super::T>, u64)>;

/// What the check works with, the initial states first.
pub(super) struct Checked<'c> {
    pub all: &'c [&'c Case],
    pub alive: &'c [bool],
    pub proving: &'c [bool],
    /// Whether the check ends at the first claim that fails, or fact too.
    pub first: Option<Say>,
    /// The claims that are asked with all lemmas already, by the place of the step.
    pub wide: &'c BTreeSet<(usize, usize)>,
}

/// Completed `open_ahead` outcome: open sites, work spent, and recorded trail notes.
pub(super) type OpenAhead = (BTreeSet<(u32, Kind)>, u64, Vec<trail::Note>);

/// The places where one step may overflow or panic, or the start.
pub(super) struct Risk<'r> {
    pub case: &'r Case,
    pub when: &'r [super::T],
    pub sites: &'r [Site],
}

impl<'r> Risk<'r> {
    pub(super) fn all(&self) -> impl Iterator<Item = &'r Site> + Clone {
        self.sites.iter().chain(&self.case.spilled)
    }
}

/// Those of the start and of each step.
pub(super) fn risks<'r>(system: &'r System<'_>, start: &'r Case, cases: &'r [Case]) -> Vec<Risk<'r>> {
    let steps = system.transitions.iter().map(|s| (s.bare.as_ref().unwrap_or(&s.when).as_slice(), s.sites.as_slice()));
    let starts = [(system.starts.as_slice(), system.start_sites.as_slice())];
    [start].into_iter().chain(cases).zip(starts.into_iter().chain(steps)).map(|(case, (when, sites))| Risk { case, when, sites }).collect()
}

/// One place where a step may overflow or panic, and what says that it does not.
struct Spot<'r> {
    risk: &'r Risk<'r>,
    at: (u32, Kind),
    safe: super::T,
}

/// What came of the questions about spots.
struct Line {
    /// The first question so far that left a place open.
    open: BTreeMap<(u32, Kind), usize>,
    /// Whether each left its place open, and what it took.
    ended: Vec<Option<(bool, Meter)>>,
    /// How many are counted, and the places that those left open.
    at: usize,
    first: BTreeSet<(u32, Kind)>,
}

impl Line {
    /// Charges `whole` with the questions that no earlier one still has to end before.
    fn count(&mut self, turns: &[(usize, Spot<'_>)], whole: &Meter) -> Result<(), Halt> {
        while let Some((is_open, meter)) = self.ended.get_mut(self.at).and_then(Option::take) {
            let place = turns[self.at].1.at;
            self.at += 1;
            if !self.first.contains(&place) {
                whole.absorb(&meter);
                if is_open {
                    self.first.insert(place);
                }
                whole.charge(meter.spent())?;
            }
        }
        Ok(())
    }
}

impl<'s> Search<'s, '_> {
    /// In which order the claims of `case` are asked: first those that share hypotheses.
    pub(super) fn order(&self, case: &Case) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.goals.len()).collect();
        order.sort_by_key(|g| (case.lens(*g).is_some(), self.covers[*g].is_none()));
        order
    }

    /// Whether a lemma that does not follow from the lemmas before it is asked about once more, with all of them.
    pub(super) fn widens(&self, case: &Case, g: usize) -> bool {
        let goal = &self.goals[g];
        case.lens(g).is_some() && goal.lemma && goal.by.is_none() && self.goals[g + 1..].iter().any(|h| h.lemma)
    }

    /// Asks about every case from `from` on. Also returns where a claim has to be asked with all lemmas, which is the
    /// same whatever the number of threads: the places that only some runs come to are left out.
    pub(super) fn ask_ahead(&self, checked: &Checked<'_>, from: usize) -> (Shown, BTreeSet<(usize, usize)>) {
        let mut errands: Vec<Errand> = Vec::new();
        let mut before = vec![0; self.goals.len()];
        for (place, case) in checked.all.iter().enumerate().skip(from) {
            let open = |g: &usize| checked.proving[*g] && !self.is_apart(*g) && !self.goals[*g].given && case.claims[*g].is_some_and(|t| self.terms.as_bool(t) != Some(true));
            let (apart, together): (Vec<usize>, Vec<usize>) = self.order(case).into_iter().filter(open).partition(|g| self.singly(case, *g));
            let (own, together): (Vec<usize>, Vec<usize>) = together.into_iter().partition(|g| self.goals[*g].by.is_some());
            errands.extend((!together.is_empty()).then_some(Errand { place, goals: together, wave: 0 }));
            errands.extend(own.into_iter().map(|g| Errand { place, goals: vec![g], wave: 0 }));
            for g in apart {
                errands.push(Errand { place, goals: vec![g], wave: self.lessons.wave(g, before[g]) });
                before[g] += 1;
            }
        }
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(errands.len());
        if workers < 2 && !checked.all.iter().any(|case| (0..self.goals.len()).any(|g| self.widens(case, g))) {
            return Default::default();
        }
        let meter = self.meter.apart(self.meter.left());
        let narrow = Mutex::new(BTreeSet::new());
        let shown = Mutex::new(Shown::new());
        // Where each claim first failed. The check does not ask about it again after that.
        let failed: Vec<AtomicUsize> = self.goals.iter().map(|_| AtomicUsize::new(usize::MAX)).collect();
        // The first place at which the check may end.
        let end = AtomicUsize::new(usize::MAX);
        // Which claims are asked about at once depends on where each fails, so that comes first.
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| -> Result<(), Halt> {
                    let mut z3 = self.guide()?;
                    while let Some(errand) = errands.get(next.fetch_add(1, Relaxed)) {
                        self.glance(&mut z3, checked, errand, &failed, &meter)?;
                    }
                    Ok(())
                });
            }
        });
        let mut lessons = self.lessons.clone();
        for wave in 0..=LAST_WAVE {
            let errands: Vec<&Errand> = errands.iter().filter(|e| e.wave == wave).collect();
            let (next, learned) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()));
            std::thread::scope(|scope| {
                for _ in 0..workers.min(errands.len()) {
                    scope.spawn(|| -> Result<(), Halt> {
                        let mut own = self.apart(&meter);
                        own.lessons = lessons.clone();
                        let mut z3 = own.solver()?;
                        while let Some(errand) = errands.get(next.fetch_add(1, Relaxed)) {
                            if errand.place <= end.load(Relaxed) {
                                let work = z3.work;
                                let Some((verdict, used)) = own.run(&mut z3, checked, errand, (&failed, &end), &narrow)? else { continue };
                                let name = (errand.place, errand.goals[0]);
                                if verdict == Verdict::Unsat {
                                    shown.lock().unwrap().insert(name, (used.clone(), z3.work - work));
                                }
                                learned.lock().unwrap().insert(name, used);
                            }
                        }
                        Ok(())
                    });
                }
            });
            let sure = |(place, g): &(usize, usize)| *place <= end.load(Relaxed) && *place <= failed[*g].load(Relaxed);
            for ((_, g), used) in learned.into_inner().unwrap().into_iter().filter(|(at, _)| sure(at)) {
                lessons.learn(g, &used);
            }
            narrow.lock().unwrap().retain(sure);
        }
        (shown.into_inner().unwrap(), narrow.into_inner().unwrap())
    }

    /// What a step is taken to know when the question is whether it overflows or panics.
    pub(super) fn risked(&self, risk: &Risk<'_>, alive: &[bool], proving: &[bool]) -> Vec<super::T> {
        self.hypotheses(risk.case, risk.when.iter().chain(&self.system.shape).copied().collect(), alive, proving)
    }

    /// Whether a step keeps clear of an overflow or panic, which `safe` says. Where a program has messages, a few of
    /// the `hypotheses` usually tell. Each question stands by itself, so that its answer serves whoever asks it next.
    pub(super) fn averted(&mut self, z3: &mut Solver, risk: &Risk<'_>, hypotheses: &[super::T], safe: super::T, kind: Kind) -> Result<Verdict, Halt> {
        let known: Vec<super::T> = risk.when.iter().chain(&self.system.shape).copied().collect();
        let name = self.risk_named(risk, hypotheses, safe);
        if trail::is_open(name, kind) {
            return Ok(Verdict::Unknown);
        }
        let few = !self.system.world.mail.families.is_empty();
        let work = z3.work;
        let verdict = if few {
            let lemmas: Vec<super::T> = risk.case.known.iter().flatten().copied().collect();
            self.judged(z3, &Question { known: &known, others: hypotheses, stated: &[], lemmas: &lemmas, claim: safe, skolems: &[] }, None)?.0
        } else {
            z3.reset()?;
            let mut declared = Set::default();
            self.assume(z3, hypotheses, &mut declared)?;
            self.refute(z3, &[safe], &mut declared)?
        };
        if verdict != Verdict::Unsat && (few || trail::is_costly(z3.work - work)) {
            self.meter.note(trail::open(name));
        }
        Ok(verdict)
    }

    fn risk_named(&mut self, risk: &Risk<'_>, hypotheses: &[super::T], safe: super::T) -> trail::Name {
        let known: Vec<super::T> = risk.when.iter().chain(&self.system.shape).chain(hypotheses).copied().collect();
        self.named(hypotheses.len(), &known, safe)
    }

    /// Asks whether each step in `all` can overflow or panic, as if none did. `open` are the places
    /// known to. Returns the complete set of open sites, work spent, and notes when all sites finish.
    pub(super) fn open_ahead(&self, all: &[Risk<'_>], open: &BTreeSet<(u32, Kind)>, alive: &[bool], proving: &[bool]) -> Option<OpenAhead> {
        let meter = self.meter.apart(self.meter.left());
        let mut own = self.apart(&meter);
        let mut open = open.clone();
        let mut spots: Vec<Spot<'_>> = Vec::new();
        for risk in all {
            open.extend(risk.case.presumed.iter().map(|s| (s.line, s.kind)));
            let sites = risk.all().filter(|s| !open.contains(&(s.line, s.kind)));
            // In the order in which the check makes these terms, which their names tell.
            let safe: Vec<super::T> = sites.clone().map(|s| own.terms.not(s.when)).collect();
            spots.extend(sites.zip(&safe).map(|(s, safe)| Spot { risk, at: (s.line, s.kind), safe: *safe }));
        }
        let told = own.told(all, alive, proving);
        open.extend(&told);
        spots.retain(|spot| !told.contains(&spot.at));
        own.terms.settle();
        let complete = own.spots_ahead(spots, alive, proving, &mut open);
        complete.then(|| (open, meter.spent(), meter.noted().0))
    }

    /// The lines that the file says are open. It names one process that may fail at each, and nobody needs to know of
    /// the others.
    pub(super) fn told(&mut self, all: &[Risk<'_>], alive: &[bool], proving: &[bool]) -> BTreeSet<(u32, Kind)> {
        let mut told = BTreeSet::new();
        for risk in all.iter().filter(|_| trail::grants()) {
            let mut hypotheses = None;
            for site in risk.all() {
                let at = (site.line, site.kind);
                if !told.contains(&at) {
                    let safe = self.terms.not(site.when);
                    let hypotheses = hypotheses.get_or_insert_with(|| self.risked(risk, alive, proving));
                    if trail::is_open(self.risk_named(risk, hypotheses, safe), site.kind) {
                        told.insert(at);
                    }
                }
            }
        }
        told
    }

    /// One process that may fail at a line leaves the line open, so each line is asked about once before any twice.
    /// Counts those questions, and keeps their notes, that would be asked one after another, whichever worker is faster.
    /// Whether that is no more work than there is.
    fn spots_ahead(&self, spots: Vec<Spot<'_>>, alive: &[bool], proving: &[bool], found: &mut BTreeSet<(u32, Kind)>) -> bool {
        let mut seen: BTreeMap<(u32, Kind), usize> = BTreeMap::new();
        let mut turns: Vec<(usize, Spot<'_>)> = spots.into_iter().map(|s| (*seen.entry(s.at).and_modify(|n| *n += 1).or_default(), s)).collect();
        turns.sort_by_key(|(turn, _)| *turn);
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(turns.len());
        let (next, complete) = (AtomicUsize::new(0), AtomicBool::new(true));
        let most = self.meter.left();
        let line = Mutex::new(Line { open: BTreeMap::new(), ended: turns.iter().map(|_| None).collect(), at: 0, first: BTreeSet::new() });
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    let Ok(mut z3) = self.solver() else {
                        complete.store(false, Relaxed);
                        return;
                    };
                    loop {
                        let n = next.fetch_add(1, Relaxed);
                        let Some((_, spot)) = turns.get(n).filter(|_| complete.load(Relaxed)) else { break };
                        let needless = line.lock().unwrap().open.get(&spot.at).is_some_and(|first| *first < n);
                        let meter = self.meter.apart(most);
                        let is_open = !needless && {
                            let mut own = self.apart(&meter);
                            let hypotheses = own.risked(spot.risk, alive, proving);
                            match own.averted(&mut z3, spot.risk, &hypotheses, spot.safe, spot.at.1) {
                                Ok(verdict) => verdict != Verdict::Unsat,
                                Err(Halt::Work) if meter.left() > 0 => true,
                                Err(Halt::Failed(why)) if super::super::solver::died(&why) => true,
                                Err(_) => {
                                    complete.store(false, Relaxed);
                                    return;
                                }
                            }
                        };
                        let mut line = line.lock().unwrap();
                        if is_open {
                            line.open.entry(spot.at).and_modify(|first| *first = n.min(*first)).or_insert(n);
                        }
                        line.ended[n] = Some((is_open, meter));
                        if line.count(&turns, self.meter).is_err() {
                            complete.store(false, Relaxed);
                        }
                    }
                    self.solvers.lock().unwrap().push(z3);
                });
            }
        });
        found.extend(line.into_inner().unwrap().first);
        complete.load(Relaxed)
    }

    /// Asks for each pair whether its claim follows from `given` and its own hypotheses.
    pub(super) fn each_ahead(&mut self, given: &[super::T], asked: &[(Vec<super::T>, super::T)]) {
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(asked.len());
        if workers < 2 {
            return;
        }
        self.terms.settle();
        let meter = self.meter.apart(self.meter.left());
        let (own, next) = (self.apart(&meter), AtomicUsize::new(0));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| -> Result<(), Halt> {
                    let mut z3 = own.solver()?;
                    while let Some((more, claim)) = asked.get(next.fetch_add(1, Relaxed)) {
                        z3.reset()?;
                        let mut declared = Set::default();
                        let all: Vec<super::T> = given.iter().chain(more).copied().collect();
                        own.assume(&mut z3, &all, &mut declared)?;
                        own.refute(&mut z3, &[*claim], &mut declared)?;
                    }
                    Ok(())
                });
            }
        });
    }

    /// A search for the same claims that shares nothing that changes.
    pub(super) fn apart<'m>(&self, meter: &'m Meter) -> Search<'m, 'm>
    where
        's: 'm,
    {
        Search {
            system: self.system,
            terms: self.terms.clone(),
            goals: self.goals,
            meter,
            names: Default::default(),
            solvers: Mutex::default(),
            covers: self.covers.clone(),
            seeks: self.seeks,
            reached: Default::default(),
            generic: Default::default(),
            unknown: Set::default(),
            rested: Default::default(),
            heard: Vec::new(),
            leans: None,
            lessons: self.lessons.clone(),
            trims: self.trims,
            integral: self.integral,
            only: self.only.clone(),
            prints: Default::default(),
            foretold: Default::default(),
            foretold_open: None,
            mail_wraps: false,
        }
    }

    /// Finds the claims that have a counterexample in one case, without z3.
    fn glance(&self, z3: &mut Solver, checked: &Checked<'_>, errand: &Errand, failed: &[AtomicUsize], meter: &Meter) -> Result<(), Halt> {
        let Checked { all, alive, proving, .. } = *checked;
        let case = all[errand.place];
        let Some(&g) = errand.goals.first().filter(|g| !self.singly(case, **g)) else { return Ok(()) };
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(z3, &self.against(case, g, alive, proving, &BTreeSet::new()), &mut declared)?;
        let mut told = false;
        for &g in &errand.goals {
            let Some(claim) = case.claims[g].filter(|_| failed[g].load(Relaxed) >= errand.place) else { continue };
            if self.covers[g].is_none() && !std::mem::replace(&mut told, true) {
                self.assume(z3, &self.after(case, alive, &self.usable(g, proving), true), &mut declared)?;
            }
            self.doubt(z3, &[claim], &mut declared)?;
            if z3.seems(meter)? == Some(Verdict::Sat) {
                failed[g].fetch_min(errand.place, Relaxed);
            }
            z3.send("(pop)\n")?;
        }
        Ok(())
    }

    /// Returns whether a claim that is asked by itself holds, and on what, empty if nobody knows.
    fn run(&mut self, z3: &mut Solver, checked: &Checked<'_>, errand: &Errand, (failed, end): (&[AtomicUsize], &AtomicUsize), narrow: &Mutex<BTreeSet<(usize, usize)>>) -> Result<Option<(Verdict, Vec<super::T>)>, Halt> {
        let Checked { all, alive, proving, first, wide } = *checked;
        let case = all[errand.place];
        let mut declared = Set::default();
        let (mut ready, mut told, mut rested) = (false, false, None);
        let open: Vec<usize> = errand.goals.iter().copied().filter(|g| failed[*g].load(Relaxed) >= errand.place).collect();
        let (mut grouped, mut sure, mut assumed) = (BTreeSet::new(), BTreeSet::new(), 0);
        for &g in &open {
            let Some(claim) = case.claims[g] else { continue };
            let verdict = if self.singly(case, g) {
                let others = self.against(case, g, alive, proving, &BTreeSet::new());
                let (verdict, used) = self.focused(z3, case, g, &others)?;
                rested = Some((verdict, used.unwrap_or_default()));
                verdict
            } else {
                if !std::mem::replace(&mut ready, true) {
                    let hypotheses = self.against(case, g, alive, proving, &BTreeSet::new());
                    z3.reset()?;
                    self.assume(z3, &hypotheses, &mut declared)?;
                    assumed = hypotheses.len();
                }
                if self.covers[g].is_none() && !std::mem::replace(&mut told, true) {
                    self.assume(z3, &self.after(case, alive, &self.usable(g, proving), true), &mut declared)?;
                }
                if grouped.insert(g) {
                    let like: Vec<usize> = open.iter().copied().filter(|h| self.covers[*h].is_none() == self.covers[g].is_none()).collect();
                    sure.extend(self.together(z3, case, &like, (assumed, &mut declared))?);
                    grouped.extend(like);
                }
                if sure.contains(&g) {
                    continue;
                }
                let verdict = self.refute(z3, &[claim], &mut declared)?;
                z3.send("(pop)\n")?;
                verdict
            };
            if verdict != Verdict::Unsat && errand.place > 0 && self.widens(case, g) && !wide.contains(&(errand.place, g)) {
                narrow.lock().unwrap().insert((errand.place, g));
            } else if verdict != Verdict::Unsat {
                failed[g].fetch_min(errand.place, Relaxed);
                if first == Some(Say::Every) || first.is_some() && !self.goals[g].helper {
                    end.fetch_min(errand.place, Relaxed);
                }
            }
        }
        Ok(rested)
    }

    /// Whether a claim is asked by itself, from few hypotheses on. In a program with messages all of them
    /// together are many.
    pub(super) fn singly(&self, case: &Case, g: usize) -> bool {
        case.lens(g).is_some() || (!self.system.world.mail.families.is_empty() && self.covers[g].is_none())
    }

    /// Asks about a claim that has a view of its own of the step, or none where the step has many hypotheses.
    pub(super) fn focused(&mut self, z3: &mut Solver, case: &Case, g: usize, others: &[super::T]) -> Result<(Verdict, Option<Vec<super::T>>), Halt> {
        let Some(t) = case.claims[g] else { return Ok((Verdict::Unknown, None)) };
        let Some(l) = case.lens(g) else {
            let skolems = case.chosen.get(g).map_or(&[][..], |c| &c.skolems);
            return self.judged(z3, &Question { known: &case.given, others, stated: &[], lemmas: &[], claim: t, skolems }, Some(g));
        };
        let known: Vec<super::T> = case.given.iter().chain(&l.known[g]).copied().collect();
        let [stated, lemmas] = [&l.stated, &l.known].map(|all| all.iter().flatten().copied().collect::<Vec<super::T>>());
        self.judged(z3, &Question { known: &known, others, stated: &stated, lemmas: &lemmas, claim: l.claim.unwrap_or(t), skolems: &case.chosen[g].skolems }, Some(g))
    }
}
