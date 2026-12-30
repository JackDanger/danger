//! Asks the questions that a check of the claims is about to ask, several at a time.
//!
//! What comes of them is only that their answers are kept. The check itself then goes through the
//! same questions in its own order, charges the same work and decides alone, so no outcome depends
//! on what was asked here or on whether it was asked in time.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::super::saved::trail;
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

/// What the check works with, the initial states first.
pub(super) struct Checked<'c> {
    pub all: &'c [&'c Case],
    pub alive: &'c [bool],
    pub proving: &'c [bool],
    /// Whether the check ends at the first claim that fails, or fact too.
    pub first: Option<Say>,
}

/// The places where one step may overflow or panic, or the start.
pub(super) struct Risk<'r> {
    pub case: &'r Case,
    pub when: &'r [super::T],
    pub sites: &'r [Site],
}

/// One place where a step may overflow or panic, and what says that it does not.
struct Spot<'r> {
    risk: &'r Risk<'r>,
    at: (u32, Kind),
    safe: super::T,
}

impl Search<'_, '_> {
    /// In which order the claims of `case` are asked: first those that share hypotheses.
    pub(super) fn order(&self, case: &Case) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.goals.len()).collect();
        order.sort_by_key(|g| (case.lens(*g).is_some(), self.covers[*g].is_none()));
        order
    }

    /// Asks about every case from `from` on.
    pub(super) fn ask_ahead(&self, checked: &Checked<'_>, from: usize) {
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
        if workers < 2 {
            return;
        }
        let meter = self.meter.apart(self.meter.left());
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
                                let used = own.run(&mut z3, checked, errand, (&failed, &end))?;
                                learned.lock().unwrap().extend(used.map(|used| ((errand.place, errand.goals[0]), used)));
                            }
                        }
                        Ok(())
                    });
                }
            });
            for ((_, g), used) in learned.into_inner().unwrap() {
                lessons.learn(g, &used);
            }
        }
    }

    /// What a step is taken to know when the question is whether it overflows or panics.
    pub(super) fn risked(&self, risk: &Risk<'_>, alive: &[bool], proving: &[bool]) -> Vec<super::T> {
        self.hypotheses(risk.case, risk.when.iter().chain(&self.system.shape).copied().collect(), alive, proving)
    }

    /// Whether a step keeps clear of an overflow or panic, which `safe` says. A few of the `hypotheses`
    /// usually tell.
    pub(super) fn averted(&mut self, z3: &mut Solver, risk: &Risk<'_>, hypotheses: &[super::T], safe: super::T, kind: Kind) -> Result<Verdict, Halt> {
        let known: Vec<super::T> = risk.when.iter().chain(&self.system.shape).copied().collect();
        let name = self.risk_named(risk, hypotheses, safe);
        if trail::is_open(name, kind) {
            return Ok(Verdict::Unknown);
        }
        let lemmas: Vec<super::T> = risk.case.known.iter().flatten().copied().collect();
        let verdict = self.judged(z3, &Question { known: &known, others: hypotheses, stated: &[], lemmas: &lemmas, claim: safe, skolems: &[] }, None)?.0;
        if verdict != Verdict::Unsat {
            self.meter.note(trail::open(name));
        }
        Ok(verdict)
    }

    /// The same where the solver holds all hypotheses, as `declared` says.
    pub(super) fn averted_by_all(&mut self, z3: &mut Solver, risk: &Risk<'_>, hypotheses: &[super::T], (safe, kind): (super::T, Kind), declared: &mut Set) -> Result<Verdict, Halt> {
        let name = self.risk_named(risk, hypotheses, safe);
        if trail::is_open(name, kind) {
            return Ok(Verdict::Unknown);
        }
        let work = z3.work;
        let verdict = self.refute(z3, &[safe], declared);
        // Also after work ran out: the next line must not be asked about as if this one failed.
        z3.send("(pop)\n")?;
        if matches!(verdict, Ok(Verdict::Sat | Verdict::Unknown)) && trail::is_costly(z3.work - work) {
            self.meter.note(trail::open(name));
        }
        verdict
    }

    fn risk_named(&mut self, risk: &Risk<'_>, hypotheses: &[super::T], safe: super::T) -> trail::Name {
        let known: Vec<super::T> = risk.when.iter().chain(&self.system.shape).chain(hypotheses).copied().collect();
        self.named(hypotheses.len(), &known, safe)
    }

    /// Asks whether each step in `all` can overflow or panic, as if none did. `open` are the places
    /// known to.
    pub(super) fn open_ahead(&self, all: &[Risk<'_>], open: &BTreeSet<(u32, Kind)>, alive: &[bool], proving: &[bool]) {
        let meter = self.meter.apart(self.meter.left());
        let mut own = self.apart(&meter);
        let mut open = open.clone();
        let mut spots: Vec<Spot<'_>> = Vec::new();
        for risk in all {
            open.extend(risk.case.presumed.iter().map(|s| (s.line, s.kind)));
            let sites = risk.sites.iter().chain(&risk.case.spilled).filter(|s| !open.contains(&(s.line, s.kind)));
            // In the order in which the check makes these terms, which their names tell.
            let safe: Vec<super::T> = sites.clone().map(|s| own.terms.not(s.when)).collect();
            spots.extend(sites.zip(&safe).map(|(s, safe)| Spot { risk, at: (s.line, s.kind), safe: *safe }));
        }
        // The file names one process that may fail at a line. Nobody needs to know of the others.
        let mut told = BTreeSet::new();
        for spot in spots.iter().filter(|_| trail::grants()) {
            if !told.contains(&spot.at) && trail::is_open(own.risk_named(spot.risk, &self.risked(spot.risk, alive, proving), spot.safe), spot.at.1) {
                told.insert(spot.at);
            }
        }
        spots.retain(|spot| !told.contains(&spot.at));
        if !self.system.world.mail.families.is_empty() {
            return own.spots_ahead(spots, alive, proving);
        }
        let errands: Vec<&[Spot<'_>]> = spots.chunk_by(|a, b| std::ptr::eq(a.risk, b.risk)).collect();
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(errands.len());
        if workers < 2 {
            return;
        }
        let (own, next, open) = (&own, AtomicUsize::new(0), Mutex::new(BTreeSet::new()));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| -> Result<(), Halt> {
                    let mut z3 = own.solver()?;
                    while let Some(spots) = errands.get(next.fetch_add(1, Relaxed)) {
                        z3.reset()?;
                        let mut declared = Set::default();
                        own.assume(&mut z3, &own.risked(spots[0].risk, alive, proving), &mut declared)?;
                        for spot in *spots {
                            if open.lock().unwrap().contains(&spot.at) {
                                continue;
                            }
                            if own.refute(&mut z3, &[spot.safe], &mut declared)? != Verdict::Unsat {
                                open.lock().unwrap().insert(spot.at);
                            }
                            z3.send("(pop)\n")?;
                        }
                    }
                    Ok(())
                });
            }
        });
    }

    /// The same for steps with messages, where each question starts from few hypotheses. One process
    /// that may fail at a line leaves the line open, so each line is asked about once before any twice.
    fn spots_ahead(&self, spots: Vec<Spot<'_>>, alive: &[bool], proving: &[bool]) {
        let mut seen: BTreeMap<(u32, Kind), usize> = BTreeMap::new();
        let mut turns: Vec<(usize, Spot<'_>)> = spots.into_iter().map(|s| (*seen.entry(s.at).and_modify(|n| *n += 1).or_default(), s)).collect();
        turns.sort_by_key(|(turn, _)| *turn);
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(turns.len());
        let (next, open) = (AtomicUsize::new(0), Mutex::new(BTreeSet::new()));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| -> Result<(), Halt> {
                    let mut own = self.apart(self.meter);
                    let mut z3 = own.solver()?;
                    while let Some((_, spot)) = turns.get(next.fetch_add(1, Relaxed)) {
                        if open.lock().unwrap().contains(&spot.at) {
                            continue;
                        }
                        let hypotheses = own.risked(spot.risk, alive, proving);
                        if own.averted(&mut z3, spot.risk, &hypotheses, spot.safe, spot.at.1)? != Verdict::Unsat {
                            open.lock().unwrap().insert(spot.at);
                        }
                    }
                    Ok(())
                });
            }
        });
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
    pub(super) fn apart<'m>(&'m self, meter: &'m Meter) -> Search<'m, 'm> {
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

    /// Returns what a claim that is asked by itself rests on, empty if nobody knows.
    fn run(&mut self, z3: &mut Solver, checked: &Checked<'_>, errand: &Errand, (failed, end): (&[AtomicUsize], &AtomicUsize)) -> Result<Option<Vec<super::T>>, Halt> {
        let Checked { all, alive, proving, first } = *checked;
        let case = all[errand.place];
        let mut declared = Set::default();
        let (mut ready, mut told, mut rested) = (false, false, None);
        let open: Vec<usize> = errand.goals.iter().copied().filter(|g| failed[*g].load(Relaxed) >= errand.place).collect();
        let (mut grouped, mut sure) = (BTreeSet::new(), BTreeSet::new());
        for &g in &open {
            let Some(claim) = case.claims[g] else { continue };
            let verdict = if self.singly(case, g) {
                let others = self.against(case, g, alive, proving, &BTreeSet::new());
                let (verdict, used) = self.focused(z3, case, g, &others)?;
                rested = Some(used.unwrap_or_default());
                verdict
            } else {
                if !std::mem::replace(&mut ready, true) {
                    let hypotheses = self.against(case, g, alive, proving, &BTreeSet::new());
                    z3.reset()?;
                    self.assume(z3, &hypotheses, &mut declared)?;
                }
                if self.covers[g].is_none() && !std::mem::replace(&mut told, true) {
                    self.assume(z3, &self.after(case, alive, &self.usable(g, proving), true), &mut declared)?;
                }
                if grouped.insert(g) {
                    let like: Vec<usize> = open.iter().copied().filter(|h| self.covers[*h].is_none() == self.covers[g].is_none()).collect();
                    sure.extend(self.together(z3, case, &like, &mut declared)?);
                    grouped.extend(like);
                }
                if sure.contains(&g) {
                    continue;
                }
                let verdict = self.refute(z3, &[claim], &mut declared)?;
                z3.send("(pop)\n")?;
                verdict
            };
            if verdict != Verdict::Unsat {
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
