//! How one claim is asked of the solver by itself: with few hypotheses first, then with all, and
//! last in parts and by cases.

use std::collections::{BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::super::solver::{labelled, number, Ask, Halt, Meter, Solver, Verdict};
use super::super::saved::trail;
use super::super::term::{Env, Scalar, Set, Sort, Terms, Value, T};
use super::Search;

/// How many values a claim's arbitrary value may take for a hard question to be split by them, and
/// how many questions may come of that.
const FEW_VALUES: u64 = 8;
const MOST_CASES: u64 = 64;
/// How often a question may gain hypotheses, and how many it gains at a time.
pub(super) const ROUNDS: usize = 60;
const STATED: usize = 4;
const GAINED: usize = 12;
const LARGE: usize = 4;
/// The most terms in a hypothesis that counts as small.
const SMALL: usize = 24;
/// The work of a first look at a question, past which it is asked over integers.
const AT_ONCE: u64 = 150_000;
/// Added to the way that settled a question by its cases.
const BY_CASES: u32 = 32;
/// The most work for finding which hypotheses prove one part of a claim.
const CORE: u64 = 20_000_000;
/// Thresholds for splitting hard branchy step queries on `ite` conditions.
const BIG_STEP_SIZE: usize = 300;
const BRANCH_DEPTH: usize = 6;
const BRANCH_LEAVES: usize = 64;
const DECIDING_VALUES: usize = 16;
const DECIDING_KNOWN: usize = 64;

/// What proved each claim at the steps before, which the question about the next step starts from.
///
/// Steps are asked about in waves, and those of a wave learn from the waves before it only. So each
/// question is the same one whether the steps are asked about in turn or many at a time.
#[derive(Clone, Default)]
pub(super) struct Lessons {
    /// The terms from here on may stand for something else in another search.
    shared: T,
    /// For each claim, what each of its steps so far rested on.
    each: Vec<Vec<Vec<T>>>,
}

/// How many steps of a claim come before each wave.
const WAVES: [usize; 3] = [0, 1, 4];

impl Lessons {
    pub fn over(terms: &Terms, claims: usize) -> Lessons {
        Lessons { shared: terms.len() as T, each: vec![Vec::new(); claims] }
    }

    /// The wave of the step of claim `g` that comes `more` steps after the ones learned from.
    pub fn wave(&self, g: usize, more: usize) -> usize {
        let place = self.each[g].len() + more;
        WAVES.iter().rposition(|start| *start <= place).unwrap_or_default()
    }

    pub fn learn(&mut self, g: usize, used: &[T]) {
        let shared = self.shared;
        self.each[g].push(used.iter().copied().filter(|t| *t < shared).collect());
    }

    fn of(&self, g: usize) -> Set {
        self.each.get(g).map(|all| all[..WAVES[self.wave(g, 0)]].iter().flatten().copied().collect()).unwrap_or_default()
    }
}

pub(super) const LAST_WAVE: usize = WAVES.len() - 1;

pub(super) struct Prepared {
    all: Vec<T>,
    base_prints: Vec<u64>,
}

#[derive(Clone, Copy)]
pub(super) struct Question<'a> {
    pub known: &'a [T],
    pub others: &'a [T],
    /// Which of the hypotheses to try before others: what lemmas say after the step, and before it.
    pub stated: &'a [T],
    pub lemmas: &'a [T],
    pub claim: T,
    pub skolems: &'a [T],
}

impl Search<'_, '_> {
    /// Whether `claims` all follow from `hypotheses`, asked of a solver that keeps nothing else.
    /// `Unsat` says that they do.
    pub(super) fn follow(&self, z3: &mut Solver, hypotheses: &[T], claims: &[T], effort: Ask) -> Result<Verdict, Halt> {
        Ok(self.asked(z3, hypotheses, claims, effort, &mut 0)?.0)
    }

    /// Also returns the terms that the solver knows by name. `from` is what settled the last such question.
    fn asked(&self, z3: &mut Solver, hypotheses: &[T], claims: &[T], effort: Ask, from: &mut usize) -> Result<(Verdict, Set), Halt> {
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(z3, hypotheses, &mut declared)?;
        let mut text = String::new();
        for t in claims {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        let broken: Vec<String> = claims.iter().map(|t| format!("(not {})", self.terms.text(*t))).collect();
        z3.send(&format!("{text}(assert (or false {}))\n", broken.join(" ")))?;
        Ok((z3.check_step(effort, from, self.meter)?, declared))
    }

    pub(super) fn prepare(&mut self, known: &[T], others: &[T]) -> Prepared {
        let mut all = parts(&self.terms, &[known, others].concat());
        all.sort_by_cached_key(|t| self.prints.of(&self.terms, *t));
        let mut base_prints: Vec<u64> = known.iter().map(|t| self.prints.of(&self.terms, *t)).collect();
        base_prints.sort_unstable();
        Prepared { all, base_prints }
    }

    pub(super) fn judged_prepared(&mut self, z3: &mut Solver, known: &[T], others: &[T], prep: &Prepared, claim: T) -> Result<(Verdict, Option<Vec<T>>), Halt> {
        labelled("overflow or panic", || {
            let mut each = parts(&self.terms, &[claim]);
            each.sort_by_cached_key(|t| self.prints.of(&self.terms, *t));
            let first = [Set::default(), Set::default()];
            let work = z3.work;
            let claim_print = self.prints.of(&self.terms, claim);
            let name = prep.base_prints.iter().copied().chain([claim_print]).fold(trail::Name::of(prep.all.len()), trail::Name::and);
            let told = trail::ask(name);
            if let Some(needed) = &told {
                z3.expected = true;
                let (each_slice, skolems) = if needed.parts.len() == 1 && each.len() > 1 { (std::slice::from_ref(&claim), None) } else { (&each[..], Some(&[][..])) };
                let retraced = self.retraced(z3, &prep.all, &first, (each_slice, skolems), needed);
                z3.expected = false;
                if let Some((verdict, used)) = retraced? {
                    self.traced(name, None, z3.work - work, ("as the file says", verdict));
                    self.meter.note((name, needed.clone(), z3.work - work));
                    return Ok((verdict, used));
                }
            }
            let question = Question { known, others, stated: &[], lemmas: &[], claim, skolems: &[] };
            let found = self.sought(z3, &question, None, (name, &prep.all, &first, &each));
            if let Ok((verdict, _)) = &found {
                self.traced(name, None, z3.work - work, (if told.is_some() { "not as the file says" } else { "not in the file" }, *verdict));
            }
            found
        })
    }

    /// Whether the claim follows from what is `known` and from `others`. It starts from `known`
    /// alone and what proved claim `like` before, and takes from `others` what each counterexample contradicts.
    pub(super) fn judged(&mut self, z3: &mut Solver, question: &Question<'_>, like: Option<usize>) -> Result<(Verdict, Option<Vec<T>>), Halt> {
        let about = like.map_or("overflow or panic", |g| self.goals[g].name);
        labelled(about, || self.answered(z3, question, like))
    }

    fn answered(&mut self, z3: &mut Solver, question: &Question<'_>, like: Option<usize>) -> Result<(Verdict, Option<Vec<T>>), Halt> {
        let Question { known, others, stated, lemmas, claim, skolems } = *question;
        let mut each = parts(&self.terms, &[claim]);
        each.sort_by_cached_key(|t| self.prints.of(&self.terms, *t));
        let first = [parts(&self.terms, stated).into_iter().collect(), parts(&self.terms, lemmas).into_iter().collect()];
        let mut all = parts(&self.terms, &[known, others].concat());
        all.sort_by_cached_key(|t| self.prints.of(&self.terms, *t));
        let work = z3.work;
        let name = self.named(all.len(), known, claim);
        let told = trail::ask(name);
        if let Some(needed) = &told {
            z3.expected = true;
            // One entry may stand for the claim as a whole, if a glance settled that.
            let (each, skolems) = if needed.parts.len() == 1 && each.len() > 1 { (std::slice::from_ref(&claim), None) } else { (&each[..], Some(skolems)) };
            let retraced = self.retraced(z3, &all, &first, (each, skolems), needed);
            z3.expected = false;
            if let Some((verdict, used)) = retraced? {
                self.traced(name, like, z3.work - work, ("as the file says", verdict));
                self.meter.note((name, needed.clone(), z3.work - work));
                return Ok((verdict, used));
            }
        }
        let found = self.sought(z3, question, like, (name, &all, &first, &each));
        if let Ok((verdict, _)) = &found {
            self.traced(name, like, z3.work - work, (if told.is_some() { "not as the file says" } else { "not in the file" }, *verdict));
        }
        found
    }

    pub(super) fn traced(&self, name: trail::Name, like: Option<usize>, work: u64, (how, verdict): (&str, Verdict)) {
        if trail::is_costly(work) && super::super::solver::tracing() {
            eprintln!("danger prove: question {:08x} of `{}`, {how}: {verdict:?}, {work} units", name.short(), like.map_or("a line", |g| self.goals[g].name));
        }
    }

    /// [`Self::judged`] without the file.
    #[allow(clippy::type_complexity)]
    fn sought(&mut self, z3: &mut Solver, question: &Question<'_>, like: Option<usize>, (name, all, first, each): (trail::Name, &[T], &[Set; 2], &[T])) -> Result<(Verdict, Option<Vec<T>>), Halt> {
        let Question { known, others, claim, skolems, .. } = *question;
        let work = z3.work;
        let lesson: Set = like.map(|g| self.lessons.of(g)).unwrap_or_default();
        if self.integral {
            let (mut used, mut left): (Vec<T>, Vec<T>) = all.iter().partition(|t| lesson.contains(t) || known.contains(t));
            let mut way = 0;
            match self.pursued(z3, &mut used, &mut left, first, claim, None, &mut way, ROUNDS)? {
                Verdict::Unsat => {
                    self.keep(z3, (name, all), &[(claim, way, used.clone())], z3.work - work)?;
                    return Ok((Verdict::Unsat, Some(used)));
                }
                Verdict::Sat => return Ok((Verdict::Sat, None)),
                Verdict::Unknown => {}
            }
            if let Some(shown) = self.numbered(z3, known, &lesson, (name, all, first, each))? {
                return Ok(shown);
            }
        }
        let mut whole = true;
        let mut used = parts(&self.terms, known);
        let mut left = parts(&self.terms, others);
        let own: Set = used.iter().copied().collect();
        used.extend(left.iter().filter(|t| lesson.contains(t) && !own.contains(t)));
        left.retain(|t| !own.contains(t) && !lesson.contains(t));
        if each.len() > 1 && !self.integral {
            match self.pursued(z3, &mut used, &mut left, first, claim, None, &mut 0, ROUNDS)? {
                Verdict::Unsat => return Ok((Verdict::Unsat, Some(used))),
                Verdict::Sat => return Ok((Verdict::Sat, None)),
                Verdict::Unknown => {}
            }
        }
        let mut needed = Vec::new();
        for &part in each {
            let mut way = 0;
            let verdict = self.pursued(z3, &mut used, &mut left, first, part, Some(skolems), &mut way, ROUNDS)?;
            needed.push((part, way, used.clone()));
            match verdict {
                Verdict::Unsat => continue,
                Verdict::Sat => return Ok((Verdict::Sat, None)),
                Verdict::Unknown => {}
            }
            if !self.integral && self.terms.subtracts() {
                match self.numbered(z3, known, &lesson, (name, all, first, &[part]))? {
                    Some((Verdict::Unsat, _)) => {
                        whole = false;
                        continue;
                    }
                    Some((Verdict::Sat, _)) => return Ok((Verdict::Sat, None)),
                    _ => {}
                }
            }
            let mut tried_split = false;
            if self.terms.size(part) >= BIG_STEP_SIZE && self.terms.ite_guards(&[part]).len() >= 3 || self.terms.ite_guards(known).len() >= 5 {
                tried_split = true;
                match self.split_branches(z3, known, others, first, part, skolems)? {
                    Verdict::Unsat => {
                        whole = false;
                        continue;
                    }
                    Verdict::Sat => return Ok((Verdict::Sat, None)),
                    Verdict::Unknown => {}
                }
            }
            if left.is_empty() {
                if !tried_split {
                    match self.split_branches(z3, known, others, first, part, skolems)? {
                        Verdict::Unsat => {
                            whole = false;
                            continue;
                        }
                        Verdict::Sat => return Ok((Verdict::Sat, None)),
                        Verdict::Unknown => {}
                    }
                }
                if let Some(v) = self.split_indexed_word(z3, known, others, part, skolems)? {
                    match v {
                        Verdict::Unsat => {
                            whole = false;
                            continue;
                        }
                        Verdict::Sat => return Ok((Verdict::Sat, None)),
                        Verdict::Unknown => {}
                    }
                }
                if let Some(v) = self.split_deciding_word(z3, known, others, part, skolems)? {
                    match v {
                        Verdict::Unsat => {
                            whole = false;
                            continue;
                        }
                        Verdict::Sat => return Ok((Verdict::Sat, None)),
                        Verdict::Unknown => {}
                    }
                }
                return Ok((Verdict::Unknown, None));
            }
            let verdict = self.follow(z3, &[known, others].concat(), &[part], Ask::Full)?;
            if verdict == Verdict::Unknown && !tried_split {
                match self.split_branches(z3, known, others, first, part, skolems)? {
                    Verdict::Unsat => {
                        whole = false;
                        continue;
                    }
                    Verdict::Sat => return Ok((Verdict::Sat, None)),
                    Verdict::Unknown => {}
                }
            }
            if verdict == Verdict::Unknown {
                if let Some(v) = self.split_indexed_word(z3, known, others, part, skolems)? {
                    match v {
                        Verdict::Unsat => {
                            whole = false;
                            continue;
                        }
                        Verdict::Sat => return Ok((Verdict::Sat, None)),
                        Verdict::Unknown => {}
                    }
                }
            }
            if verdict == Verdict::Unknown {
                if let Some(v) = self.split_deciding_word(z3, known, others, part, skolems)? {
                    match v {
                        Verdict::Unsat => {
                            whole = false;
                            continue;
                        }
                        Verdict::Sat => return Ok((Verdict::Sat, None)),
                        Verdict::Unknown => {}
                    }
                }
            }
            if verdict != Verdict::Unsat {
                return Ok((verdict, None));
            }
            whole = false;
        }
        if whole {
            self.keep(z3, (name, all), &needed, z3.work - work)?;
        }
        Ok((Verdict::Unsat, whole.then_some(used)))
    }

    /// What a file calls the question whether `claim` follows from `known` and what else is among `many`.
    pub(super) fn named(&mut self, many: usize, known: &[T], claim: T) -> trail::Name {
        let mut prints: Vec<u64> = known.iter().map(|t| self.prints.of(&self.terms, *t)).collect();
        prints.sort_unstable();
        prints.push(self.prints.of(&self.terms, claim));
        prints.into_iter().fold(trail::Name::of(many), trail::Name::and)
    }

    /// The verdict on each part of a claim from what the file says that it needs. Nothing if that does not tell.
    #[allow(clippy::type_complexity)]
    fn retraced(&mut self, z3: &mut Solver, all: &[T], first: &[Set; 2], (each, skolems): (&[T], Option<&[T]>), needed: &trail::Needed) -> Result<Option<(Verdict, Option<Vec<T>>)>, Halt> {
        if each.len() != needed.parts.len() {
            return Ok(None);
        }
        let mut whole: Vec<T> = Vec::new();
        for (claim, trail::Part { way, places }) in each.iter().zip(&needed.parts) {
            let mut used: Vec<T> = places.iter().filter_map(|k| all.get(*k as usize)).copied().collect();
            let few: Set = used.iter().copied().collect();
            let mut left: Vec<T> = all.iter().copied().filter(|t| !few.contains(t)).collect();
            match self.pursued(z3, &mut used, &mut left, first, *claim, skolems, &mut way.clone(), ROUNDS)? {
                Verdict::Unsat => whole.extend(used),
                Verdict::Sat => return Ok(Some((Verdict::Sat, None))),
                Verdict::Unknown => return Ok(None),
            }
        }
        Ok(Some((Verdict::Unsat, Some(parts(&self.terms, &whole)))))
    }

    /// Whether `given` and `asked` cannot all be true, shown from the few of them that a file names.
    pub(super) fn excluded(&mut self, z3: &mut Solver, given: &[T], asked: &[T]) -> Result<bool, Halt> {
        let (all, name, no) = self.excluding(given, asked);
        let Some(needed) = trail::ask(name) else { return Ok(false) };
        let work = z3.work;
        z3.expected = true;
        let shown = self.retraced(z3, &all, &Default::default(), (&[no], Some(&[])), &needed);
        z3.expected = false;
        let shown = matches!(shown?, Some((Verdict::Unsat, _)));
        if shown {
            self.meter.note((name, needed, z3.work - work));
        }
        Ok(shown)
    }

    /// Asks for each present entry in `asked` what [`Self::excluded`] is about to ask, all at once.
    pub(super) fn excluded_ahead(&mut self, given: &[T], asked: &[Option<&[T]>]) -> Vec<Option<(bool, Meter)>> {
        let non_empty = asked.iter().filter(|a| a.is_some()).count();
        let avail = std::thread::available_parallelism().map_or(1, usize::from);
        if non_empty < 2 || avail < 2 {
            return (0..asked.len()).map(|_| None).collect();
        }
        self.terms.settle();
        let out: Vec<Mutex<Option<(bool, Meter)>>> = (0..asked.len()).map(|_| Mutex::new(None)).collect();
        let next = AtomicUsize::new(0);
        let workers = avail.min(8).min(non_empty);
        let now: &Self = self;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let out = &out;
                let next = &next;
                scope.spawn(move || {
                    let mut z3 = match now.solver() {
                        Ok(z3) => z3,
                        Err(_) => return,
                    };
                    loop {
                        let idx = next.fetch_add(1, Relaxed);
                        let Some(slot) = asked.get(idx) else { break };
                        let Some(some) = slot else { continue };
                        let meter = now.meter.apart(now.meter.left());
                        let mut own = now.apart(&meter);
                        if let Ok(shown) = own.excluded(&mut z3, given, some) {
                            *out[idx].lock().unwrap() = Some((shown, meter));
                        }
                    }
                    now.solvers.lock().unwrap().push(z3);
                });
            }
        });
        out.into_iter().map(|m| m.into_inner().unwrap()).collect()
    }

    /// Notes for each of `shown` from which few of `given` and it z3 shows that not all are true, which it did with that work.
    pub(super) fn note_excluded(&mut self, given: &[T], shown: Vec<(Vec<T>, u64)>) -> Result<(), Halt> {
        let costly: Vec<_> = shown.into_iter().filter(|(_, work)| trail::is_costly(*work)).collect();
        if costly.is_empty() || !self.meter.notes_whole() {
            return Ok(());
        }
        self.terms.settle();
        let now: &Self = self;
        let few = super::super::side_by_side(&costly, |(asked, _)| now.apart(now.meter).noted(given, asked));
        for ((_, work), few) in costly.into_iter().zip(few) {
            if let Some((name, needed)) = few? {
                self.meter.note((name, needed, work));
            }
        }
        Ok(())
    }

    /// A few of `given` and `asked` from which z3 shows that not all are true, as a file names them.
    pub(super) fn noted(&mut self, given: &[T], asked: &[T]) -> Result<Option<(trail::Name, trail::Needed)>, Halt> {
        let (all, name, no) = self.excluding(given, asked);
        let Some((way, few)) = self.trimmed(&mut self.solver()?, &all, no, CORE)? else { return Ok(None) };
        let few: Set = few.into_iter().collect();
        let places = (0..).zip(&all).filter(|(_, t)| few.contains(*t)).map(|(k, _)| k).collect();
        Ok(Some((name, trail::Needed { parts: vec![trail::Part { way, places }] })))
    }

    /// Notes for each part of a claim what proved it, and by which way, if that is worth an entry.
    fn keep(&self, z3: &mut Solver, (name, all): (trail::Name, &[T]), needed: &[(T, u32, Vec<T>)], work: u64) -> Result<(), Halt> {
        if !trail::is_costly(work) {
            return Ok(());
        }
        // The order in which a check that starts from the file sends them.
        let order: HashMap<T, usize> = all.iter().enumerate().map(|(k, t)| (*t, k)).collect();
        let mut kept = Vec::new();
        for (part, way, used) in needed {
            let mut used = used.clone();
            used.sort_unstable_by_key(|t| order.get(t));
            let (way, used) = if self.trims { self.trimmed(z3, &used, *part, work)?.unwrap_or((*way, used)) } else { (*way, used) };
            let used: Set = used.into_iter().collect();
            kept.push(trail::Part { way, places: (0..).zip(all).filter(|(_, t)| used.contains(*t)).map(|(k, _)| k).collect() });
        }
        self.meter.note((name, trail::Needed { parts: kept }, work));
        Ok(())
    }

    fn excluding(&mut self, given: &[T], asked: &[T]) -> (Vec<T>, trail::Name, T) {
        let mut all = parts(&self.terms, &[given, asked].concat());
        all.sort_by_cached_key(|t| self.prints.of(&self.terms, *t));
        let no = self.terms.bool(false);
        (all.clone(), self.named(all.len(), asked, no), no)
    }

    /// The few of `used` from which z3 proves `claim`, and the way that proves it from those with the least work.
    /// The attempt does not pay for it.
    fn trimmed(&self, z3: &mut Solver, used: &[T], claim: T, work: u64) -> Result<Option<(u32, Vec<T>)>, Halt> {
        let most = (2 * work).clamp(500_000, CORE);
        let found = self.trimmed_within(z3, used, claim, (most, &self.meter.apart(4 * most)));
        match found {
            Err(Halt::Work) => Ok(None),
            Err(Halt::Failed(why)) if super::super::solver::died(&why) => Ok(None),
            found => found,
        }
    }

    fn trimmed_within(&self, z3: &mut Solver, used: &[T], claim: T, (most, meter): (u64, &Meter)) -> Result<Option<(u32, Vec<T>)>, Halt> {
        z3.reset()?;
        let (mut declared, mut text) = (Set::default(), String::from("(set-option :produce-unsat-cores true)\n"));
        for t in used.iter().chain([&claim]) {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        for (n, t) in used.iter().enumerate() {
            text.push_str(&format!("(assert (! {} :named h{n}))\n", self.terms.text(*t)));
        }
        z3.send(&format!("{text}(assert (not {}))\n", self.terms.text(claim)))?;
        let core = if z3.shows(most, meter)? { z3.core()? } else { None };
        let Some(core) = core else { return Ok(None) };
        let core: BTreeSet<usize> = core.into_iter().collect();
        let few: Vec<T> = core.into_iter().filter_map(|n| used.get(n)).copied().collect();
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(z3, &few, &mut declared)?;
        let mut text = String::new();
        self.terms.declare(claim, &mut declared, &mut text);
        z3.send(&format!("{text}(assert (or false (not {})))\n", self.terms.text(claim)))?;
        Ok(z3.cheapest(most, meter)?.map(|way| (way, few)))
    }

    /// Whether `claim` follows from a few of `others`, and those that were tried. `Unknown` says that all
    /// have to be asked at once, or that `rounds` did not tell.
    pub(super) fn by_few(&mut self, z3: &mut Solver, others: &[T], claim: T, rounds: usize) -> Result<(Verdict, Vec<T>), Halt> {
        let (mut used, mut left) = (Vec::new(), parts(&self.terms, others));
        for part in parts(&self.terms, &[claim]) {
            let verdict = self.pursued(z3, &mut used, &mut left, &Default::default(), part, Some(&[]), &mut 0, rounds)?;
            if verdict != Verdict::Unsat {
                return Ok((verdict, used));
            }
        }
        Ok((Verdict::Unsat, used))
    }

    /// Whether a few hypotheses prove `claim`. They stay in `used`, since they may serve again. A
    /// question that is hard as a whole is split into cases. `Sat` says that some state agrees with
    /// every hypothesis and not with the claim, and `Unknown` that all have to be asked at once. Without
    /// `skolems` it gives up as soon as a question is hard, or takes as much as asking over integers. `way`
    /// is what to try first, and becomes what settled the question.
    #[allow(clippy::too_many_arguments)]
    fn pursued(&mut self, z3: &mut Solver, used: &mut Vec<T>, left: &mut Vec<T>, first: &[Set; 2], claim: T, skolems: Option<&[T]>, way: &mut u32, most: usize) -> Result<Verdict, Halt> {
        let mut cases = vec![Vec::new()];
        let told = std::mem::take(way);
        let mut whole = told & BY_CASES == 0 || skolems.is_none();
        if !whole {
            cases = self.split(z3, &[&used[..], left].concat(), skolems.unwrap_or_default())?;
        }
        let (mut rounds, work) = (0, z3.work);
        let mut from = (told % BY_CASES).saturating_sub(1) as usize;
        let mut declared = Set::default();
        // What the solver has not heard yet of the question that it holds, if it holds one.
        let mut news: Option<usize> = None;
        while let Some(case) = cases.last() {
            let effort = if skolems.is_none() { Ask::Glance } else if whole { Ask::Short } else { Ask::Full };
            let verdict = match news.take() {
                Some(known) => {
                    self.assume(z3, &used[known..], &mut declared)?;
                    if skolems.is_none() { z3.check_step(effort, &mut 0, self.meter)? } else { z3.check_again(self.meter)? }
                }
                None => {
                    let verdict;
                    (verdict, declared) = self.asked(z3, &[used, &case[..]].concat(), &[claim], effort, &mut from)?;
                    verdict
                }
            };
            match verdict {
                Verdict::Unsat => {
                    *way = (*way).max(z3.way());
                    cases.pop();
                    continue;
                }
                Verdict::Unknown if whole && skolems.is_some() => {
                    cases = self.split(z3, &[&used[..], left].concat(), skolems.unwrap_or_default())?;
                    whole = false;
                    *way = 0;
                    continue;
                }
                Verdict::Unknown => return Ok(Verdict::Unknown),
                Verdict::Sat => {}
            }
            let (gained, mut env) = self.contradicted(z3, &declared, left, first)?;
            rounds += 1;
            if gained.is_empty() {
                let mut holds = |t: &T| self.terms.word(*t, &mut env, &mut Value::zero) != 0;
                let agrees = used.iter().chain(case).all(&mut holds) && !holds(&claim);
                return Ok(if agrees { Verdict::Sat } else { Verdict::Unknown });
            }
            // What a file names for a question is all that it needs, or the entry is about another one.
            let most = if z3.expected { 0 } else { most };
            if rounds > most || (self.integral && skolems.is_none() && z3.work - work >= AT_ONCE) {
                return Ok(Verdict::Unknown);
            }
            left.retain(|t| !gained.contains(t));
            let from = used.len();
            used.extend(gained);
            used[from..].sort_unstable();
            news = Some(from);
        }
        *way += if whole { 0 } else { BY_CASES };
        Ok(Verdict::Unsat)
    }

    /// Some of `left` that are false in the solver's counterexample, and that state. What lemmas say after the step
    /// comes first, since a claim often follows from that alone, and then lemmas and small ones.
    fn contradicted(&self, z3: &mut Solver, declared: &Set, left: &[T], [stated, lemmas]: &[Set; 2]) -> Result<(Set, Env), Halt> {
        let leaves = self.terms.leaves(declared);
        let names: Vec<String> = leaves.iter().map(|t| self.terms.text(*t)).collect();
        let values = z3.values(&names)?;
        let known: Vec<(T, u64)> = leaves.into_iter().zip(&values).filter_map(|(t, v)| Some((t, number(v)?))).collect();
        let mut env = self.terms.environment(&known);
        let mut broken: Vec<(usize, T)> = Vec::new();
        for t in left {
            if self.terms.word(*t, &mut env, &mut Value::zero) == 0 {
                broken.push((self.terms.size(*t), *t));
            }
        }
        self.meter.charge(env.len() as u64)?;
        broken.sort_unstable();
        let after: Set = broken.iter().filter(|(_, t)| stated.contains(t)).take(STATED).map(|(_, t)| *t).collect();
        if !after.is_empty() {
            return Ok((after, env));
        }
        let before = broken.iter().filter(|(_, t)| lemmas.contains(t)).take(STATED);
        let small = broken.iter().filter(|(size, t)| *size <= SMALL && !lemmas.contains(t)).take(GAINED);
        let gained: Set = before.chain(small).map(|(_, t)| *t).collect();
        Ok((if gained.is_empty() { broken.iter().take(LARGE).map(|(_, t)| *t).collect() } else { gained }, env))
    }

    /// The cases of `skolems` that can take only a few values, such as the index of a process.
    fn split(&mut self, z3: &mut Solver, hypotheses: &[T], skolems: &[T]) -> Result<Vec<Vec<T>>, Halt> {
        let mut cases = vec![Vec::new()];
        let words: Vec<T> = skolems.iter().copied().filter(|s| self.terms.sort(*s) == Sort::Scalar(Scalar::Bv(64))).collect();
        if words.is_empty() {
            return Ok(cases);
        }
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(z3, hypotheses, &mut declared)?;
        for s in words {
            if cases.len() as u64 * FEW_VALUES > MOST_CASES {
                break;
            }
            let most = self.terms.bv(64, FEW_VALUES);
            let few = self.terms.cmp("bvult", s, most);
            self.doubt(z3, &[few], &mut declared)?;
            let verdict = z3.check_once(self.meter)?;
            z3.send("(pop)\n")?;
            if verdict != Verdict::Unsat {
                continue;
            }
            let values: Vec<T> = (0..FEW_VALUES).map(|n| self.terms.bv(64, n)).collect();
            let each: Vec<T> = values.into_iter().map(|n| self.terms.eq(s, n)).collect();
            cases = cases.iter().flat_map(|case| each.iter().map(move |is| [case.as_slice(), &[*is]].concat())).collect();
        }
        Ok(cases)
    }

    fn pick_branch_guard(&self, roots: &[T], forbidden: &Set) -> Option<T> {
        self.terms.ite_guards(roots).into_iter().map(|(c, _)| c).find(|c| !forbidden.contains(c))
    }

    fn simplify_branch(&mut self, items: &[T], cond: T, holds: bool) -> Vec<T> {
        let mut map = HashMap::new();
        map.insert(cond, self.terms.bool(holds));
        let simplified: Vec<T> = items.iter().map(|t| self.terms.moved(*t, &mut map)).collect();
        parts(&self.terms, &simplified)
    }

    fn split_branches(&mut self, z3: &mut Solver, known: &[T], others: &[T], first: &[Set; 2], claim: T, skolems: &[T]) -> Result<Verdict, Halt> {
        let mut worklist = vec![(Set::default(), known.to_vec(), others.to_vec(), claim, 0usize)];
        let mut leaves_solved = 0usize;
        let false_t = self.terms.bool(false);
        while let Some((branch_conds, cur_known, cur_others, cur_claim, depth)) = worklist.pop() {
            if self.terms.as_bool(cur_claim) == Some(true) || cur_known.iter().any(|t| self.terms.as_bool(*t) == Some(false)) {
                leaves_solved += 1;
                continue;
            }
            if depth > 0 {
                if self.follow(z3, &cur_known, &[false_t], Ask::Glance)? == Verdict::Unsat {
                    leaves_solved += 1;
                    continue;
                }
                let mut used = parts(&self.terms, &cur_known);
                let mut left = parts(&self.terms, &cur_others);
                let mut way = 0;
                match self.pursued(z3, &mut used, &mut left, first, cur_claim, Some(skolems), &mut way, ROUNDS)? {
                    Verdict::Unsat => {
                        leaves_solved += 1;
                        continue;
                    }
                    Verdict::Sat => return Ok(Verdict::Sat),
                    Verdict::Unknown => {}
                }
            }
            let cond = self
                .pick_branch_guard(&[cur_claim], &branch_conds)
                .or_else(|| self.pick_branch_guard(&cur_known, &branch_conds));
            if depth >= BRANCH_DEPTH || leaves_solved + worklist.len() + 2 > BRANCH_LEAVES || cond.is_none() {
                if depth == 0 {
                    return Ok(Verdict::Unknown);
                }
                let verdict = self.follow(z3, &[cur_known, cur_others].concat(), &[cur_claim], Ask::Full)?;
                match verdict {
                    Verdict::Unsat => {
                        leaves_solved += 1;
                        continue;
                    }
                    other => return Ok(other),
                }
            }
            let cond = cond.expect("checked Some");
            let mut next_conds = branch_conds;
            next_conds.insert(cond);
            let mut true_known = self.simplify_branch(&cur_known, cond, true);
            true_known.push(cond);
            let true_others = self.simplify_branch(&cur_others, cond, true);
            let mut map_true = HashMap::new();
            map_true.insert(cond, self.terms.bool(true));
            let true_claim = self.terms.moved(cur_claim, &mut map_true);

            let neg = self.terms.not(cond);
            let mut false_known = self.simplify_branch(&cur_known, cond, false);
            false_known.push(neg);
            let false_others = self.simplify_branch(&cur_others, cond, false);
            let mut map_false = HashMap::new();
            map_false.insert(cond, self.terms.bool(false));
            let false_claim = self.terms.moved(cur_claim, &mut map_false);

            worklist.push((next_conds.clone(), false_known, false_others, false_claim, depth + 1));
            worklist.push((next_conds, true_known, true_others, true_claim, depth + 1));
        }
        Ok(Verdict::Unsat)
    }

    fn split_indexed_word(&mut self, z3: &mut Solver, known: &[T], others: &[T], claim: T, skolems: &[T]) -> Result<Option<Verdict>, Halt> {
        let mut cands: Vec<T> = self.system.params.iter().map(|(_, t, _)| *t).collect();
        cands.extend(skolems.iter().copied());
        cands.retain(|w| self.terms.is_word(*w) && self.terms.as_bv(*w).is_none());
        if cands.is_empty() {
            return Ok(None);
        }
        let compared = self.terms.compared(&[claim], &cands);
        let Some((p, eq)) = cands.into_iter().zip(compared).filter(|(_, (eq, _, _))| eq.len() >= 8).max_by_key(|(_, (eq, _, _))| eq.len()).map(|(p, (eq, _, _))| (p, eq)) else {
            return Ok(None);
        };
        let w = self.terms.width(p);
        let hi = self
            .system
            .world
            .limits
            .get(&p)
            .copied()
            .filter(|&l| l <= 1024)
            .or_else(|| eq.iter().copied().max().filter(|&m| m <= 1024));
        let Some(hi) = hi else { return Ok(None) };
        let limit_t = self.terms.bv(w, hi);
        let bounded = self.terms.cmp("bvule", p, limit_t);
        if self.follow(z3, &[known, others].concat(), &[bounded], Ask::Glance)? != Verdict::Unsat {
            return Ok(None);
        }
        let mut buckets: HashMap<(Vec<T>, Vec<T>, T), u64> = HashMap::new();
        let mut order = Vec::new();
        for k in 0..=hi {
            let kv = self.terms.bv(w, k);
            let spec_claim = self.terms.specialize(claim, p, kv);
            if self.terms.as_bool(spec_claim) == Some(true) {
                continue;
            }
            let spec_known: Vec<T> = known
                .iter()
                .filter_map(|&t| {
                    let s = self.terms.specialize(t, p, kv);
                    (self.terms.as_bool(s) != Some(true)).then_some(s)
                })
                .collect();
            if spec_known.iter().any(|&t| self.terms.as_bool(t) == Some(false)) {
                continue;
            }
            let spec_others: Vec<T> = others
                .iter()
                .filter_map(|&t| {
                    let s = self.terms.specialize(t, p, kv);
                    (self.terms.as_bool(s) != Some(true)).then_some(s)
                })
                .collect();
            let key = (spec_known, spec_others, spec_claim);
            if let std::collections::hash_map::Entry::Vacant(e) = buckets.entry(key) {
                order.push((e.key().clone(), k));
                e.insert(k);
            }
        }
        for ((spec_known, spec_others, spec_claim), sample_k) in order {
            let kv = self.terms.bv(w, sample_k);
            let pin = self.terms.eq(p, kv);
            let mut hyps = spec_known;
            hyps.extend(spec_others);
            hyps.push(pin);
            match self.follow(z3, &hyps, &[spec_claim], Ask::Short)? {
                Verdict::Unsat => {}
                Verdict::Sat => return Ok(Some(Verdict::Sat)),
                Verdict::Unknown => return Ok(Some(Verdict::Unknown)),
            }
        }
        Ok(Some(Verdict::Unsat))
    }

    pub(in crate::formal::control) fn split_deciding_word(&mut self, z3: &mut Solver, known: &[T], others: &[T], claim: T, skolems: &[T]) -> Result<Option<Verdict>, Halt> {
        let view = super::super::facts::view(&self.terms, &self.system.state);
        let mut cands: Vec<T> = view.globals.values().map(|(t, _)| *t).collect();
        for slot in &view.slots {
            cands.extend(slot.locals.values().map(|(t, _)| *t));
        }
        cands.extend(self.system.params.iter().map(|(_, t, _)| *t));
        cands.extend(skolems.iter().copied());
        cands.retain(|w| self.terms.is_word(*w) && self.terms.as_bv(*w).is_none());
        cands.sort_unstable();
        cands.dedup();
        if cands.is_empty() {
            return Ok(None);
        }
        let mut roots = Vec::with_capacity(1 + known.len().min(DECIDING_KNOWN));
        roots.push(claim);
        roots.extend(known.iter().copied().take(DECIDING_KNOWN));
        let found = self.terms.compared(&roots, &cands);
        let Some((word, values)) = cands
            .into_iter()
            .zip(found)
            .filter(|(_, (eq, bounds, _))| !eq.is_empty() || !bounds.is_empty())
            .filter_map(|(w, (eq, bounds, many))| {
                let vals: Vec<u64> = eq.iter().copied().chain(bounds).collect::<BTreeSet<_>>().into_iter().collect();
                (1..=DECIDING_VALUES).contains(&vals.len()).then_some((w, vals, eq.len(), many))
            })
            .max_by_key(|(_, _, eq_len, many)| (*eq_len, *many))
            .map(|(w, vals, _, _)| (w, vals))
        else {
            return Ok(None);
        };
        let width = self.terms.width(word);
        for v in &values {
            let kv = self.terms.bv(width, *v);
            let spec_claim = self.terms.specialize(claim, word, kv);
            if self.terms.as_bool(spec_claim) == Some(true) {
                continue;
            }
            let mut hyps: Vec<T> = known
                .iter()
                .filter_map(|&t| {
                    let s = self.terms.specialize(t, word, kv);
                    (self.terms.as_bool(s) != Some(true)).then_some(s)
                })
                .collect();
            if hyps.iter().any(|&t| self.terms.as_bool(t) == Some(false)) {
                continue;
            }
            hyps.extend(others.iter().filter_map(|&t| {
                let s = self.terms.specialize(t, word, kv);
                (self.terms.as_bool(s) != Some(true)).then_some(s)
            }));
            if hyps.iter().any(|&t| self.terms.as_bool(t) == Some(false)) {
                continue;
            }
            hyps.push(self.terms.eq(word, kv));
            match self.follow(z3, &hyps, &[spec_claim], Ask::Short)? {
                Verdict::Unsat => {}
                Verdict::Sat => return Ok(Some(Verdict::Sat)),
                Verdict::Unknown => return Ok(Some(Verdict::Unknown)),
            }
        }
        let mut outside = known.to_vec();
        outside.extend_from_slice(others);
        for v in &values {
            let kv = self.terms.bv(width, *v);
            let eq = self.terms.eq(word, kv);
            outside.push(self.terms.not(eq));
        }
        match self.follow(z3, &outside, &[claim], Ask::Short)? {
            Verdict::Unsat => Ok(Some(Verdict::Unsat)),
            Verdict::Sat => Ok(Some(Verdict::Sat)),
            Verdict::Unknown => Ok(Some(Verdict::Unknown)),
        }
    }
}

/// The conjuncts of `all`.
pub fn parts(terms: &Terms, all: &[T]) -> Vec<T> {
    let mut seen = Set::default();
    let mut out = Vec::new();
    for t in all {
        let each: &[T] = match terms.applied(*t) {
            Some(("and", parts)) => parts,
            _ => std::slice::from_ref(t),
        };
        out.extend(each.iter().filter(|t| terms.as_bool(**t) != Some(true) && seen.insert(**t)));
    }
    out
}
