//! Claims that read nothing but the params. No step changes what they say, so each is one question
//! for the solver, asked by itself and beside the others. Induction could add nothing to the answer.
//! A transition compares two states, so each is for the induction.

mod split;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::Instant;

use super::super::claims::Subject;
use super::super::Finding;
use super::eval::{Kind, Reading, Site};
use super::infer::{breaks, claim, Failure, Gap, Goal, Id, Outcome, Overflow};
use super::facts::Keys;
use super::solver::{number, Ask, Halt, Meter, Solver, Verdict};
use super::steps::{self, Setup, System};
use super::term::{Env, Set, Terms, Value, T};
use super::{elsewhere, named, report, Job};

/// What the questions about one claim may cost, in the units of [`Meter`].
const WORK: u64 = super::solver::DEFAULT_WORK;
/// What they may cost for all claims together, as long as each still gets [`LEAST`]. A file of claims
/// that are all too hard then ends in about a minute on eight cores.
const ALL: u64 = 4_000_000_000;
const LEAST: u64 = 20_000_000;

/// The values below which a counterexample is easy to run, and how many it may take to find one.
const SMALL: u64 = 64;
const TRIED: u64 = 256;
/// The most solvers at a time.
const MOST: usize = 16;

/// What became of a claim that reads only params.
pub(super) struct Decided<'j> {
    /// Its place among the goals of the program.
    pub place: usize,
    pub goal: Goal<'j>,
    pub proved: bool,
    /// It is proved, and evaluating it never overflows or panics, whatever the params.
    pub whole: bool,
    pub refuted: Option<Failure>,
    pub finding: Finding,
    /// What evaluating it may do to a run, and whether that takes other params than the model's.
    pub gaps: Vec<(Id, Gap, bool)>,
}

/// A claim as the solver is asked about it.
struct Question {
    place: usize,
    /// The claim, for a dump of its queries.
    name: String,
    /// Some params that the constraints allow make it false before an overflow.
    broken: T,
    /// Where evaluating it overflows or panics.
    sites: Vec<Site>,
}

enum Answer {
    Never,
    /// With these values of the params.
    When(Vec<u64>),
    Unknown(String, Option<danger_rt::claims::Cause>),
}

struct Ruling {
    broken: Answer,
    /// For a kind of failure, whether evaluating the claim can end in it.
    fails: BTreeMap<Kind, Answer>,
}

/// Decides each of `goals` that reads only params. The others are for the induction, and so is
/// everything in a program that it refuses, since it says why.
pub(super) fn decide<'j>(job: &Job<'j>, goals: &[Goal<'j>], offsets: &[String], guard: Instant) -> Result<Vec<Decided<'j>>, Halt> {
    let Job { program, selected, .. } = *job;
    let mut terms = Terms::default();
    let setup = Setup { program, selected, unlimited: false, pinned: &[], offsets, witnesses: false, promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false };
    let asked = |system: &System<'_>, terms: &mut Terms| -> (Set, Vec<Question>) {
        let params: Set = system.params.iter().map(|(_, t, _)| *t).collect();
        let questions = goals.iter().enumerate().filter_map(|(place, goal)| question(system, terms, &params, place, goal)).collect();
        (params, questions)
    };
    let mut own = Terms::default();
    if steps::still(&setup, &mut own).map_or(true, |system| asked(&system, &mut own).1.is_empty()) {
        return Ok(Vec::new());
    }
    let Ok(system) = steps::build(&setup, &mut terms) else { return Ok(Vec::new()) };
    let (params, questions) = asked(&system, &mut terms);
    if questions.is_empty() {
        return Ok(Vec::new());
    }
    let given: Vec<T> = system.shape.iter().copied().filter(|t| terms.free(*t).iter().all(|v| params.contains(v))).collect();
    let yes = terms.bool(true);
    let asker = Asker { system: &system, terms: &terms, given: &given, yes, guard };
    let mut z3 = Solver::start(guard)?;
    if !asker.possible(&mut z3)? {
        return Ok(Vec::new());
    }
    let rulings = asker.all(&questions, z3)?;
    Ok(questions.iter().zip(rulings).map(|(q, ruling)| concluded(job, &asker, q, goals[q.place], ruling)).collect())
}

fn question(system: &System<'_>, terms: &mut Terms, params: &Set, place: usize, goal: &Goal<'_>) -> Option<Question> {
    if goal.step {
        return None;
    }
    let says = claim(system, terms, (&system.state, None), goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).ok()?;
    if says.partial || says.sought {
        return None;
    }
    let sites: Vec<Site> = says.overflows.into_iter().chain(says.panics).collect();
    let own: Set = says.skolems.into_iter().collect();
    let reads_state = |t: T| terms.free(t).iter().any(|v| !params.contains(v) && !own.contains(v));
    if reads_state(says.holds) || sites.iter().any(|s| reads_state(s.when)) {
        return None;
    }
    let mut either: Vec<T> = sites.iter().filter(|s| s.kind == Kind::Overflow).map(|s| s.when).collect();
    either.push(says.holds);
    let fine = terms.or(&either);
    Some(Question { place, name: goal.name.to_owned(), broken: terms.not(fine), sites })
}

/// What a proved lemma about params says, for the proofs that may need it.
pub(super) fn known(system: &System<'_>, terms: &mut Terms, lemma: &Goal<'_>) -> Option<T> {
    let says = claim(system, terms, (&system.state, None), lemma, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).ok()?;
    (says.skolems.is_empty() && !says.sought).then_some(says.holds)
}

struct Asker<'s, 'a> {
    system: &'s System<'a>,
    terms: &'s Terms,
    /// What the program says of its params.
    given: &'s [T],
    yes: T,
    guard: Instant,
}

impl Asker<'_, '_> {
    /// Whether the constraints allow any params. If they allow none, every claim would hold.
    fn possible(&self, z3: &mut Solver) -> Result<bool, Halt> {
        let answer = self.ask(z3, &[self.yes], (&[], Ask::Full), &Meter::new(super::solver::scale(WORK), self.guard))?;
        Ok(!matches!(answer, Answer::Never))
    }

    /// The answers in the order of `questions`, which does not depend on which solver gives each.
    fn all(&self, questions: &[Question], first: Solver) -> Result<Vec<Ruling>, Halt> {
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(questions.len());
        let share = super::solver::scale((ALL / questions.len().max(1) as u64).clamp(LEAST, WORK));
        let next = AtomicUsize::new(0);
        let spare = Mutex::new(Some(first));
        let found: Vec<Result<Vec<(usize, Ruling)>, Halt>> = std::thread::scope(|scope| {
            let work = || {
                let mut z3 = spare.lock().unwrap().take();
                let mut out = Vec::new();
                while let Some((n, q)) = Some(next.fetch_add(1, Relaxed)).and_then(|n| Some((n, questions.get(n)?))) {
                    out.push((n, self.rule(&mut z3, q, share)?));
                }
                Ok(out)
            };
            let all: Vec<_> = (0..workers).map(|_| scope.spawn(work)).collect();
            all.into_iter().map(|w| w.join().unwrap_or_else(|_| Err(Halt::Failed("a proof worker panicked".into())))).collect()
        });
        let mut all: Vec<(usize, Ruling)> = Vec::new();
        for part in found {
            all.extend(part?);
        }
        all.sort_by_key(|(n, _)| *n);
        Ok(all.into_iter().map(|(_, ruling)| ruling).collect())
    }

    fn rule(&self, z3: &mut Option<Solver>, q: &Question, work: u64) -> Result<Ruling, Halt> {
        let meter = Meter::new(work, self.guard);
        let mut fails = BTreeMap::new();
        for kind in q.sites.iter().map(|s| s.kind).collect::<BTreeSet<_>>() {
            let any: Vec<T> = q.sites.iter().filter(|s| s.kind == kind).map(|s| s.when).collect();
            let label = format!("{}-{}", q.name, format!("{kind:?}").to_lowercase());
            fails.insert(kind, super::solver::labelled(&label, || self.settle(z3, &any, &meter))?);
        }
        let broken = super::solver::labelled(&q.name, || self.settle(z3, &[q.broken], &meter))?;
        Ok(Ruling { broken, fails })
    }

    /// Whether some params make one of `any` true. Whatever stops the solver leaves this question open
    /// and no other.
    fn settle(&self, z3: &mut Option<Solver>, any: &[T], meter: &Meter) -> Result<Answer, Halt> {
        if any.iter().all(|t| self.terms.as_bool(*t) == Some(false)) {
            return Ok(Answer::Never);
        }
        if let Some(values) = self.at_the_model(any) {
            return Ok(Answer::When(values));
        }
        let mut solver = match z3.take() {
            Some(solver) => solver,
            None => Solver::start(self.guard)?,
        };
        solver.wait_until(meter.guard());
        match self.answer(&mut solver, any, meter) {
            Ok(answer) => {
                *z3 = Some(solver);
                Ok(answer)
            }
            Err(Halt::Clock) => Err(Halt::Clock),
            Err(Halt::Work) => Ok(Answer::Unknown("z3 spent its work limit on it".into(), Some(danger_rt::claims::Cause::WorkLimit))),
            Err(Halt::Failed(why)) => Ok(Answer::Unknown(why, None)),
        }
    }

    fn answer(&self, z3: &mut Solver, any: &[T], meter: &Meter) -> Result<Answer, Halt> {
        if let Some(bound) = self.indexed_param(any) {
            let mass: usize = any.iter().map(|t| self.terms.size(*t)).sum();
            if mass >= 256 {
                if let Some(answer) = self.by_index(z3, any, bound, meter)? {
                    return Ok(answer);
                }
            } else {
                let first = self.ask(z3, any, (&[], Ask::Short), meter)?;
                if !matches!(first, Answer::Unknown(..)) {
                    return Ok(first);
                }
                if let Some(answer) = self.by_index(z3, any, bound, meter)? {
                    return Ok(answer);
                }
            }
        }
        let factors: Set = split::products(self.terms, any).iter().flat_map(|(_, a, b)| [a, b]).flat_map(|t| self.terms.free(*t)).collect();
        if !factors.is_empty() {
            let share = Meter::new(meter.left() / 2, meter.guard());
            let found = self.divided(z3, any, &factors, &share);
            meter.charge(share.spent())?;
            match found {
                Ok(Some(answer)) => return Ok(answer),
                Ok(None) | Err(Halt::Work) => {}
                Err(halt) => return Err(halt),
            }
        }
        self.ask(z3, any, (&[], Ask::Full), meter)
    }

    fn indexed_param(&self, any: &[T]) -> Option<(T, u64, u64)> {
        let top = |t: T| if self.terms.width(t) >= 64 { u64::MAX } else { (1 << self.terms.width(t)) - 1 };
        let words: Vec<T> = self.system.params.iter().map(|p| p.1).filter(|t| self.terms.is_word(*t)).collect();
        if words.is_empty() {
            return None;
        }
        let within: Vec<(T, split::Range)> = words.iter().map(|&t| (t, (0, top(t)))).collect();
        let ranges = split::Ranges::under(self.terms, &within, self.given);
        let compared = self.terms.compared(any, &words);
        let indexes = self.terms.indexes(any);
        words
            .into_iter()
            .zip(compared)
            .filter_map(|(p, (eq, _, _))| {
                let (lo, hi) = ranges.of(self.terms, p);
                let fits = lo <= hi && hi - lo <= 2048;
                if fits && (eq.len() >= 8 || indexes.contains(&p)) {
                    Some((eq.len(), hi - lo, p, lo, hi))
                } else {
                    None
                }
            })
            .max_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)))
            .map(|(_, _, p, lo, hi)| (p, lo, hi))
    }

    fn by_index(&self, z3: &mut Solver, any: &[T], (p, lo, hi): (T, u64, u64), meter: &Meter) -> Result<Option<Answer>, Halt> {
        let w = self.terms.width(p);
        let max_w = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
        let p_text = self.terms.text(p);
        let mut outside = Vec::new();
        if lo > 0 {
            outside.push(format!("(bvult {p_text} (_ bv{lo} {w}))"));
        }
        if hi < max_w {
            outside.push(format!("(bvult (_ bv{hi} {w}) {p_text})"));
        }
        if !outside.is_empty() {
            z3.reset()?;
            let (mut declared, mut text) = (Set::default(), String::new());
            let params: Vec<T> = self.system.params.iter().map(|(_, t, _)| *t).collect();
            for t in params.iter().chain(self.given) {
                self.terms.declare(*t, &mut declared, &mut text);
            }
            for t in self.given {
                text.push_str(&format!("(assert {})\n", self.terms.text(*t)));
            }
            z3.send(&format!("{text}(assert (or false {}))\n", outside.join(" ")))?;
            if z3.check_alone(Ask::Short, meter)? != Verdict::Unsat {
                return Ok(None);
            }
        }
        let mut local = self.terms.clone();
        let mut buckets: HashMap<(Vec<T>, Vec<T>), u64> = HashMap::new();
        let mut order = Vec::new();
        for k in lo..=hi {
            let kv = local.bv(w, k);
            let mut spec_given = Vec::with_capacity(self.given.len());
            let mut dead = false;
            for &g in self.given {
                let g2 = local.specialize(g, p, kv);
                match local.as_bool(g2) {
                    Some(false) => {
                        dead = true;
                        break;
                    }
                    Some(true) => {}
                    None => spec_given.push(g2),
                }
            }
            if dead {
                continue;
            }
            let mut spec_any = Vec::with_capacity(any.len());
            for &a in any {
                let a2 = local.specialize(a, p, kv);
                if local.as_bool(a2) != Some(false) {
                    spec_any.push(a2);
                }
            }
            if spec_any.is_empty() {
                continue;
            }
            let key = (spec_given, spec_any);
            if let std::collections::hash_map::Entry::Vacant(e) = buckets.entry(key) {
                order.push((e.key().clone(), k));
                e.insert(k);
            }
        }
        let params: Vec<T> = self.system.params.iter().map(|(_, t, _)| *t).collect();
        let p_pos = params.iter().position(|&t| t == p);
        for ((spec_given, spec_any), sample_k) in order {
            z3.reset()?;
            let (mut declared, mut text) = (Set::default(), String::new());
            for t in params.iter().chain(&spec_given).chain(&spec_any) {
                local.declare(*t, &mut declared, &mut text);
            }
            for &g in &spec_given {
                text.push_str(&format!("(assert {})\n", local.text(g)));
            }
            text.push_str(&format!("(assert (= {p_text} (_ bv{sample_k} {w})))\n"));
            let broken: Vec<String> = spec_any.iter().map(|t| local.text(*t)).collect();
            z3.send(&format!("{text}(assert (or false {}))\n", broken.join(" ")))?;
            match z3.check_alone(Ask::Short, meter)? {
                Verdict::Unsat => {}
                Verdict::Unknown => return Ok(None),
                Verdict::Sat => {
                    let names: Vec<String> = params.iter().map(|t| local.text(*t)).collect();
                    let mut values: Vec<u64> = z3
                        .values(&names)?
                        .iter()
                        .map(|v| number(v))
                        .collect::<Option<_>>()
                        .ok_or_else(|| Halt::Failed("unexpected z3 model".into()))?;
                    if let Some(pos) = p_pos {
                        values[pos] = sample_k;
                    }
                    return Ok(Some(Answer::When(values)));
                }
            }
        }
        Ok(Some(Answer::Never))
    }

    /// Decides `any` over parts of the params in `factors`, each half of one that was too hard, so
    /// that the highest bits are known first. None if a part has nothing left to divide.
    fn divided(&self, z3: &mut Solver, any: &[T], factors: &Set, meter: &Meter) -> Result<Option<Answer>, Halt> {
        let top = |t: T| if self.terms.width(t) >= 64 { u64::MAX } else { (1 << self.terms.width(t)) - 1 };
        let words: Vec<T> = self.system.params.iter().map(|p| p.1).filter(|t| factors.contains(t) && self.terms.is_word(*t)).collect();
        let mut left = VecDeque::from([words.iter().map(|t| (*t, (0, top(*t)))).collect::<Vec<(T, split::Range)>>()]);
        while let Some(mut within) = left.pop_front() {
            meter.charge(1)?;
            let base = split::Ranges::under(self.terms, &within, self.given);
            let possible: Vec<T> = any.iter().copied().filter(|t| !base.impossible && base.of(self.terms, *t).1 == 1).collect();
            let mut all = self.given.to_vec();
            all.extend(possible.first().filter(|_| possible.len() == 1));
            let ranges = split::Ranges::under(self.terms, &within, &all);
            if possible.is_empty() || ranges.impossible {
                continue;
            }
            for (t, range) in &mut within {
                *range = ranges.of(self.terms, *t);
            }
            let roots: Vec<T> = self.given.iter().chain(&possible).copied().collect();
            let mut lemmas = ranges.lemmas(self.terms, &roots);
            for (t, (lo, hi)) in &within {
                let (width, text) = (self.terms.width(*t), self.terms.text(*t));
                lemmas.push(format!("(and (bvule (_ bv{lo} {width}) {text}) (bvule {text} (_ bv{hi} {width})))"));
            }
            match self.ask(z3, &possible, (&lemmas, Ask::Short), meter)? {
                Answer::Never => {}
                Answer::When(values) => return Ok(Some(Answer::When(values))),
                Answer::Unknown(_, _) => {
                    let Some(widest) = (0..within.len()).max_by_key(|k| within[*k].1 .1 - within[*k].1 .0) else { return Ok(None) };
                    let (lo, hi) = within[widest].1;
                    if lo == hi {
                        return Ok(None);
                    }
                    let bit = 1 << (63 - (lo ^ hi).leading_zeros());
                    let middle = hi & !(bit - 1);
                    for half in [(lo, middle - 1), (middle, hi)] {
                        within[widest].1 = half;
                        left.push_back(within.clone());
                    }
                }
            }
        }
        Ok(Some(Answer::Never))
    }

    /// Asks with `more` that is known to be true.
    fn ask(&self, z3: &mut Solver, any: &[T], (more, effort): (&[String], Ask), meter: &Meter) -> Result<Answer, Halt> {
        z3.reset()?;
        let (mut declared, mut text) = (Set::default(), String::new());
        let params: Vec<T> = self.system.params.iter().map(|(_, t, _)| *t).collect();
        for t in params.iter().chain(self.given).chain(any) {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        for t in self.given {
            text.push_str(&format!("(assert {})\n", self.terms.text(*t)));
        }
        for lemma in more {
            text.push_str(&format!("(assert {lemma})\n"));
        }
        let broken: Vec<String> = any.iter().map(|t| self.terms.text(*t)).collect();
        z3.send(&format!("{text}(assert (or false {}))\n", broken.join(" ")))?;
        Ok(match z3.check_alone(effort, meter)? {
            Verdict::Unsat => Answer::Never,
            Verdict::Unknown => Answer::Unknown("z3 gave up on it".into(), Some(danger_rt::claims::Cause::GaveUp)),
            Verdict::Sat => {
                let names: Vec<String> = params.iter().map(|t| self.terms.text(*t)).collect();
                let values: Option<Vec<u64>> = z3.values(&names)?.iter().map(|v| number(v)).collect();
                let values = values.ok_or_else(|| Halt::Failed("unexpected z3 model".into()))?;
                Answer::When(self.smaller(any).unwrap_or(values))
            }
        })
    }

    fn with(&self, values: &[u64]) -> Env {
        self.system.params.iter().zip(values).map(|((_, t, _), v)| (*t, Value::Word(*v))).collect()
    }

    /// Whether `t` is true with these params. None if it reads something else.
    fn truth(&self, t: T, values: &[u64]) -> Option<bool> {
        let mut unknown = false;
        let value = self.terms.value(t, &mut self.with(values), &mut |sort| {
            unknown = true;
            Value::zero(sort)
        });
        (!unknown).then(|| value.word() == 1)
    }

    /// Whether the constraints allow `values`, and they make one of `any` true.
    fn shows(&self, any: &[T], values: &[u64]) -> bool {
        self.given.iter().all(|t| self.truth(*t, values) == Some(true)) && any.iter().any(|t| self.truth(*t, values) == Some(true))
    }

    /// The model's own values, if they make one of `any` true. A check of the model shows the same.
    fn at_the_model(&self, any: &[T]) -> Option<Vec<u64>> {
        let values: Vec<u64> = self.system.params.iter().map(|(_, _, v)| *v).collect::<Option<_>>()?;
        self.shows(any, &values).then_some(values)
    }

    /// Small values that make one of `any` true, which the explorer can run and a reader can follow.
    /// `any` is known to be possible.
    fn smaller(&self, any: &[T]) -> Option<Vec<u64>> {
        let count = self.system.params.len() as u32;
        let base = (2..=SMALL).rev().find(|base| base.checked_pow(count).is_some_and(|all| all <= TRIED))?;
        let digits = |n: u64| (0..count).map(|k| n / base.pow(k) % base).collect::<Vec<u64>>();
        (0..base.pow(count)).map(digits).find(|values| self.shows(any, values))
    }

    /// Whether the program starts with these params, rather than panic or overflow before it does.
    fn starts(&self, values: &[u64]) -> bool {
        let ends = self.system.start_sites.iter().filter(|s| s.kind.ends());
        !self.system.start_drawn && ends.into_iter().all(|s| self.truth(s.when, values) == Some(false))
    }

    fn named(&self, values: &[u64]) -> Vec<(String, u64)> {
        self.system.params.iter().zip(values).map(|((name, _, _), v)| (name.clone(), *v)).collect()
    }
}

fn shown(values: &[(String, u64)]) -> String {
    let lines: Vec<String> = values.iter().map(|(name, v)| format!("{name} = {v}")).collect();
    format!("    the params\n        {}", lines.join("\n        "))
}

fn concluded<'j>(job: &Job<'j>, asker: &Asker<'_, '_>, q: &Question, goal: Goal<'j>, ruling: Ruling) -> Decided<'j> {
    let mut gaps = Vec::new();
    let mut open = BTreeSet::new();
    for (kind, answer) in &ruling.fails {
        if matches!(answer, Answer::Never) {
            continue;
        }
        let line = q.sites.iter().find(|s| s.kind == *kind).map_or(goal.line, |s| s.line);
        open.insert((line, *kind));
        let what = if *kind == Kind::Overflow { "overflows" } else { "panics" };
        let (real, reason, values) = match answer {
            Answer::When(values) => (asker.starts(values), format!("evaluating `{}` {what}", goal.name), asker.named(values)),
            Answer::Unknown(why, _) => (false, format!("whether evaluating `{}` {what} is open: {why}", goal.name), Vec::new()),
            Answer::Never => continue,
        };
        let example = (!values.is_empty()).then(|| shown(&values));
        let elsewhere = real && elsewhere(asker.system, &values);
        let gap = Gap { line: Some(line), kind: Some(*kind), real, pumped: false, sure: false, reason, example, values };
        gaps.extend([Id::Panic, Id::Overflow].into_iter().filter(|id| breaks(*kind, *id)).map(|id| (id, gap.clone(), elsewhere)));
    }
    let (overflow, whole) = (if open.is_empty() { Overflow::Wraps } else { Overflow::Excluded }, open.is_empty());
    let mut outcome = Outcome { failures: BTreeMap::new(), helpers: Vec::new(), open, facts: None, builtins: Vec::new() };
    let place = q.place;
    let decided = |proved: bool, refuted, finding, gaps| Decided { place, goal, proved, whole: proved && whole, refuted, finding, gaps };
    match ruling.broken {
        Answer::Never => {}
        Answer::When(values) => {
            let (real, values) = (asker.starts(&values), asker.named(&values));
            let reason = if real { "it is false for some params, whatever the program does" } else { "it is false for some params, though a panic or overflow at the start may keep any run from them" };
            let example = Some(shown(&values));
            let failure = Failure { round: 0, real, reached: real, reason: reason.into(), example, values, movers: Vec::new(), stuck: None, cause: None, contradicted_lemmas: Vec::new() };
            outcome.failures.insert(0, failure);
        }
        Answer::Unknown(why, cause) => return decided(false, None, undecided(job, &goal, &why, cause), gaps),
    }
    let refuted = outcome.failures.get(&0).cloned();
    let finding = report(job, &[goal], asker.system, &outcome, overflow, "").swap_remove(0);
    decided(refuted.is_none(), refuted, finding, gaps)
}

/// What to say of a claim that the solver leaves open. No fact about a run would help.
fn undecided(job: &Job<'_>, goal: &Goal<'_>, why: &str, cause: Option<danger_rt::claims::Cause>) -> Finding {
    let reason = format!("{why}, and it reads only params, so no induction or helper fact can help");
    let next = format!("split `{}` into claims about fewer cases or simpler functions, limit the params with a `constraint`, or rely on `danger check` for the model's values", goal.name);
    let (analysis, noun) = named(goal);
    let finding = Finding::error(job.module, analysis, Some(goal.line), format!("{noun} `{}` is not proved: {reason}\n    next: {next}", goal.name));
    if goal.lemma {
        return finding;
    }
    finding.about(Subject { kind: danger_rt::claims::Kind::Invariant, id: goal.name.to_owned(), reason, stuck: None, elsewhere: false, run: None, movers: Vec::new(), taken: false, declined: false, cause, trace: None, next })
}
