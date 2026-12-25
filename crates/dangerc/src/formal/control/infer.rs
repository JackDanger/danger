//! Finds an inductive strengthening of the claims and certifies it.
//!
//! Every helper fact is a guess: simulation discards most wrong ones, and the solver then
//! discards each that a step from a state satisfying the rest can break. Only a round in which
//! every remaining fact is `unsat` to break, from exactly those facts, ends the search.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::eval::{Eval, Kind, Reading, Site, State, Ty, Val};
use super::solver::{number, Halt, Meter, Solver, Verdict};
use super::steps::{System, Transition};
use super::syntax::Result as Parsed;
use super::term::{Scalar, Sort, Env, Terms, Value, T};
use crate::ast::Tokens;

const WORKERS: usize = 4;
const SIMULATED: usize = 1500;
/// The work of building one term, in the solver's units.
const BUILT: u64 = 10;
const MOST: usize = 60_000;
/// The shared leaves worth relating to each other one by one.
const PAIRED: usize = 24;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Who {
    Slot(usize),
    Any(usize),
}

#[derive(Clone, Debug)]
enum Ref {
    Global(String),
    Local(usize, String),
    Fixed(T),
    At(String, Box<Ref>),
}

#[derive(Clone, Debug)]
enum Atom {
    Never,
    Is(Ref, bool),
    Compare(&'static str, Ref, Ref),
    /// The distance from the second to the first, against a bound.
    Gap(&'static str, Ref, Ref, T),
    /// The first against the second plus a bound.
    Reach(&'static str, Ref, Ref, T),
    Total(String),
}

#[derive(Clone, Debug)]
struct Guess {
    who: Vec<Who>,
    at: Vec<Option<u64>>,
    atom: Atom,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Shape {
    Bool,
    Int(u32, bool),
}

type Leaves = BTreeMap<String, (T, Shape)>;

struct View {
    globals: Leaves,
    arrays: BTreeMap<String, (T, Shape)>,
    slots: Vec<(T, T, Leaves)>,
}

fn flatten(name: &str, v: &Val, out: &mut Leaves, arrays: &mut Leaves) {
    match v {
        Val::Bool(t) => {
            out.insert(name.to_owned(), (*t, Shape::Bool));
        }
        Val::Int { .. } | Val::Struct(..) | Val::Array(_) | Val::Tuple(_) | Val::Option { .. } | Val::Result { .. } => {
            deeper(name, v, out, arrays);
        }
        Val::Words { elem, words, .. } => {
            let shape = match elem {
                Ty::Int(w, signed) => Shape::Int(*w, *signed),
                _ => Shape::Bool,
            };
            arrays.insert(name.to_owned(), (*words, shape));
        }
        _ => {}
    }
}

fn deeper(name: &str, v: &Val, out: &mut Leaves, arrays: &mut Leaves) {
    match v {
        Val::Struct(_, fields) => fields.iter().for_each(|(f, v)| flatten(&format!("{name}.{f}"), v, out, arrays)),
        Val::Array(parts) => parts.iter().enumerate().for_each(|(k, v)| flatten(&format!("{name}[{k}]"), v, out, arrays)),
        Val::Tuple(parts) => parts.iter().enumerate().for_each(|(k, v)| flatten(&format!("{name}.{k}"), v, out, arrays)),
        Val::Option { some, inner } => {
            out.insert(format!("{name}.is_some()"), (*some, Shape::Bool));
            flatten(&format!("{name}.unwrap()"), inner, out, arrays);
        }
        Val::Result { ok, good, bad } => {
            out.insert(format!("{name}.is_ok()"), (*ok, Shape::Bool));
            flatten(&format!("{name}.unwrap()"), good, out, arrays);
            flatten(&format!("{name}.unwrap_err()"), bad, out, arrays);
        }
        Val::Int { signed, t } => {
            out.insert(name.to_owned(), (*t, Shape::Int(0, *signed)));
        }
        _ => {}
    }
}

fn view(terms: &Terms, state: &State) -> View {
    let sized = |leaves: &mut Leaves| {
        for (t, shape) in leaves.values_mut() {
            if let Shape::Int(w, _) = shape {
                *w = terms.width(*t);
            }
        }
    };
    let (mut globals, mut arrays) = (Leaves::new(), Leaves::new());
    for (name, v) in &state.globals {
        flatten(name, v, &mut globals, &mut arrays);
    }
    sized(&mut globals);
    let slots = state
        .slots
        .iter()
        .map(|s| {
            let mut locals = Leaves::new();
            for (name, v) in &s.locals {
                flatten(name, v, &mut locals, &mut Leaves::new());
            }
            sized(&mut locals);
            (s.exists, s.pc, locals)
        })
        .collect();
    View { globals, arrays, slots }
}

fn instances(system: &System<'_>, who: &[Who]) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for w in who {
        let options: Vec<usize> = match w {
            Who::Slot(k) => vec![*k],
            Who::Any(set) => (0..system.state.slots.len()).filter(|k| system.state.slots[*k].set == *set).collect(),
        };
        out = out
            .into_iter()
            .flat_map(|picked: Vec<usize>| {
                options
                    .iter()
                    .filter(|k| !picked.contains(k))
                    .map(|k| picked.iter().copied().chain([*k]).collect())
                    .collect::<Vec<Vec<usize>>>()
            })
            .collect();
    }
    out
}

fn read(terms: &mut Terms, view: &View, picked: &[usize], r: &Ref) -> Option<T> {
    match r {
        Ref::Global(name) => view.globals.get(name).map(|l| l.0),
        Ref::Local(role, name) => view.slots[picked[*role]].2.get(name).map(|l| l.0),
        Ref::Fixed(t) => Some(*t),
        Ref::At(array, index) => {
            let index = read(terms, view, picked, index)?;
            let words = view.arrays.get(array)?.0;
            Some(terms.select(words, index))
        }
    }
}

fn compare(terms: &mut Terms, op: &str, a: T, b: T) -> T {
    match op {
        "==" => terms.eq(a, b),
        "!=" => {
            let same = terms.eq(a, b);
            terms.not(same)
        }
        "<" => terms.cmp("bvult", a, b),
        "<=" => terms.cmp("bvule", a, b),
        ">" => terms.cmp("bvult", b, a),
        _ => terms.cmp("bvule", b, a),
    }
}

fn stated(terms: &mut Terms, system: &System<'_>, view: &View, guess: &Guess, picked: &[usize]) -> Option<T> {
    let atom = match &guess.atom {
        Atom::Never => terms.bool(false),
        Atom::Is(r, wanted) => {
            let t = read(terms, view, picked, r)?;
            if *wanted { t } else { terms.not(t) }
        }
        Atom::Compare(op, a, b) => {
            let (a, b) = (read(terms, view, picked, a)?, read(terms, view, picked, b)?);
            compare(terms, op, a, b)
        }
        Atom::Gap(op, a, b, bound) => {
            let (a, b) = (read(terms, view, picked, a)?, read(terms, view, picked, b)?);
            let gap = terms.bin("bvsub", a, b);
            compare(terms, op, gap, *bound)
        }
        Atom::Reach(op, a, b, bound) => {
            let (a, b) = (read(terms, view, picked, a)?, read(terms, view, picked, b)?);
            let end = terms.bin("bvadd", b, *bound);
            compare(terms, op, a, end)
        }
        Atom::Total(name) => {
            let now = view.globals.get(name)?.0;
            let Val::Int { t: mut sum, .. } = system.init.globals[name] else { return None };
            for slot in &view.slots {
                if let Some((added, _)) = slot.2.get(&super::steps::tally(name)) {
                    sum = terms.bin("bvadd", sum, *added);
                }
            }
            terms.eq(now, sum)
        }
    };
    let mut unless = vec![atom];
    for (at, slot) in guess.at.iter().zip(picked) {
        let (exists, pc, _) = view.slots[*slot];
        unless.push(terms.not(exists));
        if let Some(at) = at {
            let at = terms.bv(16, *at);
            let here = terms.eq(pc, at);
            unless.push(terms.not(here));
        }
    }
    Some(terms.or(&unless))
}

fn all_instances(terms: &mut Terms, system: &System<'_>, view: &View, guess: &Guess) -> Option<Vec<T>> {
    instances(system, &guess.who).iter().map(|picked| stated(terms, system, view, guess, picked)).collect()
}

const ORDER: [&str; 6] = ["==", "!=", "<=", ">=", "<", ">"];

struct Pool {
    out: Vec<Guess>,
}

impl Pool {
    fn put(&mut self, who: &[Who], at: &[Option<u64>], atom: Atom) {
        if self.out.len() < MOST {
            self.out.push(Guess { who: who.to_vec(), at: at.to_vec(), atom });
        }
    }
}

fn guesses(terms: &mut Terms, system: &System<'_>, literals: &BTreeSet<u64>, level: Level) -> Vec<Guess> {
    let view = view(terms, &system.state);
    let mut pool = Pool { out: Vec::new() };
    for name in &system.tallied {
        pool.put(&[], &[], Atom::Total(name.clone()));
    }
    let params: Vec<(T, Shape)> = system.params.iter().map(|(_, t, _)| (*t, Shape::Int(terms.width(*t), false))).collect();
    let spans: Vec<T> = params
        .iter()
        .map(|(t, _)| *t)
        .chain(system.pinned.iter().copied())
        .filter(|t| system.offsets.contains(t))
        .filter(|t| terms.width(*t) == 64 && !matches!(terms.as_bv(*t), Some(0)))
        .collect();
    let mut fixed: BTreeMap<Shape, Vec<T>> = BTreeMap::new();
    let mut shapes: BTreeSet<Shape> = view.globals.values().chain(view.slots.iter().flat_map(|s| s.2.values())).map(|l| l.1).collect();
    shapes.extend(view.arrays.values().map(|a| a.1));
    for shape in &shapes {
        let Shape::Int(w, _) = shape else { continue };
        let entry = fixed.entry(*shape).or_default();
        for n in literals {
            if *w == 64 || *n < (1 << w) {
                entry.push(terms.bv(*w, *n));
            }
        }
        entry.extend(params.iter().filter(|(t, _)| terms.width(*t) == *w).map(|(t, _)| *t));
    }
    let known: BTreeMap<T, u64> = fixed.values().flatten().filter_map(|t| Some((*t, terms.as_bv(*t)?))).collect();
    let literal = |t: T| known.get(&t).copied();
    let atoms = |refs: &[(Ref, Shape)], beside: &[(Ref, Shape)]| -> Vec<Atom> {
        let mut out = Vec::new();
        for (a, shape) in refs {
            if *shape == Shape::Bool {
                out.extend([Atom::Is(a.clone(), true), Atom::Is(a.clone(), false)]);
                continue;
            }
            for c in fixed.get(shape).into_iter().flatten() {
                let ops = match literal(*c) {
                    Some(n) if level.terse && n > 1 => &ORDER[..0],
                    _ if level.terse => &ORDER[..2],
                    Some(0) => &ORDER[..2],
                    Some(_) => &ORDER[..4],
                    None => &ORDER[..],
                };
                out.extend(ops.iter().map(|op| Atom::Compare(op, a.clone(), Ref::Fixed(*c))));
            }
        }
        let every: Vec<&(Ref, Shape)> = refs.iter().chain(beside).collect();
        for (k, (a, shape)) in every.iter().enumerate().take(refs.len()) {
            for (b, other) in &every[k + 1..] {
                if shape != other || *shape == Shape::Bool {
                    continue;
                }
                let elements = [a, b].iter().filter(|r| matches!(r, Ref::At(..))).count();
                let ops = [&ORDER[..], &ORDER[..4], &ORDER[..1]][elements];
                out.extend(ops.iter().map(|op| Atom::Compare(op, a.clone(), b.clone())));
                if elements > 0 {
                    continue;
                }
                let private = |r: &Ref| matches!(r, Ref::Local(..));
                if matches!(shape, Shape::Int(64, false)) && !(private(a) && private(b)) {
                    for p in &spans {
                        for (x, y) in [(a, b), (b, a)] {
                            if !level.terse {
                                out.extend(["<=", "<"].map(|op| Atom::Gap(op, x.clone(), y.clone(), *p)));
                            }
                            out.extend(["<=", "<"].map(|op| Atom::Reach(op, x.clone(), y.clone(), *p)));
                        }
                    }
                }
            }
        }
        out
    };
    let globals: Vec<(Ref, Shape)> = view.globals.iter().map(|(n, l)| (Ref::Global(n.clone()), l.1)).collect();
    let globals: Vec<(Ref, Shape)> = if globals.len() > PAIRED {
        globals.into_iter().filter(|(r, _)| !matches!(r, Ref::Global(n) if n.contains('['))).collect()
    } else {
        globals
    };
    let everywhere = atoms(&globals, &[]);
    for atom in &everywhere {
        pool.put(&[], &[], atom.clone());
    }
    let whos: Vec<(Who, usize)> = {
        let mut seen = BTreeSet::new();
        system
            .state
            .slots
            .iter()
            .enumerate()
            .map(|(k, s)| (if system.world.procs[s.set].symbolic { Who::Any(s.set) } else { Who::Slot(k) }, k))
            .filter(|(who, _)| seen.insert(who.clone()))
            .collect()
    };
    let places = |slot: usize| -> Vec<u64> {
        let set = system.state.slots[slot].set;
        let boundary = system.locations[set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
        boundary.chain([system.world.procs[set].done]).collect()
    };
    let locals = |slot: usize, role: usize| -> Vec<(Ref, Shape)> {
        let linked = &system.linked[system.state.slots[slot].set];
        let wanted = |n: &str| level.private || n.starts_with("__") || linked.contains(n.split(['.', '[']).next().unwrap_or(n));
        view.slots[slot].2.iter().filter(|(n, _)| wanted(n)).map(|(n, l)| (Ref::Local(role, n.clone()), l.1)).collect()
    };
    for (who, slot) in &whos {
        let mut mine = locals(*slot, 0);
        let words: Vec<Ref> = mine.iter().filter(|(_, s)| matches!(s, Shape::Int(64, false))).map(|(r, _)| r.clone()).collect();
        for (array, (_, shape)) in view.arrays.iter().filter(|_| level.arrays) {
            for index in &words {
                mine.push((Ref::At(array.clone(), Box::new(index.clone())), *shape));
            }
        }
        let own = atoms(&mine, &globals);
        for atom in &own {
            pool.put(std::slice::from_ref(who), &[None], atom.clone());
        }
        for at in places(*slot) {
            pool.put(std::slice::from_ref(who), &[Some(at)], Atom::Never);
            for atom in own.iter().chain(&everywhere) {
                pool.put(std::slice::from_ref(who), &[Some(at)], atom.clone());
            }
        }
    }
    for (a, (who, slot)) in whos.iter().enumerate() {
        for (other, beside) in &whos[a..] {
            if slot == beside && matches!(who, Who::Slot(_)) {
                continue;
            }
            let both = [who.clone(), other.clone()];
            let (mine, theirs) = (locals(*slot, 0), locals(*beside, 1));
            let tallies = |r: &Ref| matches!(r, Ref::Local(_, n) if n.starts_with("__"));
            let mut joint: Vec<Atom> = vec![Atom::Never];
            if level.pairs {
                for (x, shape) in mine.iter().filter(|(r, _)| !tallies(r)) {
                    for (y, other) in theirs.iter().filter(|(r, _)| !tallies(r)) {
                        if shape == other && *shape != Shape::Bool {
                            joint.extend(ORDER.iter().map(|op| Atom::Compare(op, x.clone(), y.clone())));
                        }
                    }
                }
                for (x, shape) in mine.iter().chain(&theirs).filter(|(r, _)| !tallies(r)) {
                    if *shape == Shape::Bool {
                        joint.extend([Atom::Is(x.clone(), true), Atom::Is(x.clone(), false)]);
                    }
                    for c in fixed.get(shape).into_iter().flatten().take(6) {
                        joint.extend(["==", "!="].map(|op| Atom::Compare(op, x.clone(), Ref::Fixed(*c))));
                    }
                }
                for (g, shape) in &globals {
                    match shape {
                        Shape::Bool => joint.extend([Atom::Is(g.clone(), true), Atom::Is(g.clone(), false)]),
                        Shape::Int(..) => {
                            for c in fixed.get(shape).into_iter().flatten().take(6) {
                                joint.push(Atom::Compare("==", g.clone(), Ref::Fixed(*c)));
                            }
                            for (x, other) in mine.iter().chain(&theirs) {
                                if other == shape && matches!(who, Who::Any(_)) {
                                    joint.push(Atom::Compare("==", g.clone(), x.clone()));
                                }
                            }
                        }
                    }
                }
            }
            for p in places(*slot) {
                for q in places(*beside) {
                    for atom in &joint {
                        pool.put(&both, &[Some(p), Some(q)], atom.clone());
                    }
                }
            }
        }
    }
    pool.out
}

pub struct Goal<'a> {
    pub name: &'a str,
    pub line: u32,
    pub expr: &'a Tokens,
    /// A step obligation, which reads the previous state as `old`.
    pub step: bool,
}

pub struct Failure {
    /// A run reaches it: no helper fact can help.
    pub real: bool,
    pub reason: String,
    pub example: Option<String>,
    /// The values of the params in `example`, for a run that the simulation took.
    pub values: Vec<(String, u64)>,
}

pub struct Outcome {
    pub failures: BTreeMap<usize, Failure>,
    pub helpers: usize,
    /// Places the proof does not show to be free of an overflow or panic.
    pub open: BTreeSet<(u32, Kind)>,
}

struct Case {
    given: Vec<T>,
    before: Vec<Option<Vec<T>>>,
    after: Vec<Option<Vec<T>>>,
    claims: Vec<Option<T>>,
    /// The claims at the state before, as hypotheses.
    known: Vec<Option<T>>,
    /// The overflows inside the claims themselves that the case assumes away.
    spilled: Vec<Site>,
}

/// What a claim says of `state`, and where evaluating it overflows.
struct Claim {
    holds: T,
    overflows: Vec<Site>,
}

fn claim(system: &System<'_>, terms: &mut Terms, state: &State, old: Option<&State>, goal: &Goal<'_>, reading: Reading) -> Parsed<Claim> {
    let mut e = Eval::new(&system.world, terms, state.clone());
    e.old = old.cloned();
    e.reading = reading;
    let v = e.tokens(goal.expr, goal.line)?;
    let holds = e.truth(v, goal.line)?;
    let (overflows, panics): (Vec<Site>, Vec<Site>) =
        std::mem::take(&mut e.sites).into_iter().partition(|s| s.kind == Kind::Overflow);
    let mut all = vec![holds];
    for s in panics {
        all.push(e.terms.not(s.when));
    }
    Ok(Claim { holds: e.terms.and(&all), overflows })
}

struct Search<'s, 'a> {
    system: &'s System<'a>,
    terms: Terms,
    goals: &'s [Goal<'s>],
    meter: &'s Meter,
    solvers: Mutex<Vec<Solver>>,
}

/// How many facts to guess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    /// Only equalities with small constants and orders between variables.
    pub terse: bool,
    /// Relate two processes at a pair of positions, beyond excluding the pair.
    pub pairs: bool,
    /// Read shared arrays at the words a process holds.
    pub arrays: bool,
    /// Include locals that no statement uses together with shared or aux state.
    pub private: bool,
}

/// What an attempt does with integer overflow.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Overflow {
    Wraps,
    Excluded,
}

pub fn run(
    system: &System<'_>,
    terms: Terms,
    goals: &[Goal<'_>],
    literals: &BTreeSet<u64>,
    overflow: Overflow,
    level: Level,
    meter: &Meter,
) -> Result<(Outcome, Terms), Halt> {
    let mut search = Search { system, terms, goals, meter, solvers: Mutex::new(Vec::new()) };
    let outcome = search.go(literals, overflow, level)?;
    Ok((outcome, search.terms))
}

/// One instance of a guess, by the positions at which it speaks.
struct Fact {
    guess: usize,
    also: Option<(usize, u64)>,
    holds: T,
}

impl Search<'_, '_> {
    fn go(&mut self, literals: &BTreeSet<u64>, overflow: Overflow, level: Level) -> Result<Outcome, Halt> {
        let system = self.system;
        let mut pool = guesses(&mut self.terms, system, literals, level);
        let mut failures = BTreeMap::new();
        self.simulate(&mut pool, &mut failures)?;
        let cases = self.cases(&pool, overflow)?;
        let start = self.start(&pool, overflow)?;
        let mut alive: Vec<bool> = vec![true; pool.len()];
        let mut proving: Vec<bool> = (0..self.goals.len()).map(|g| !failures.contains_key(&g)).collect();
        self.possible(&start)?;
        loop {
            self.settle(&start, &cases, &mut alive, &proving)?;
            let broken = self.broken(&start, &cases, &alive, &proving)?;
            if broken.is_empty() {
                break;
            }
            for (g, failure) in broken {
                proving[g] = false;
                failures.insert(g, failure);
            }
        }
        let open = self.open(&start, &cases, &alive, &proving)?;
        let helpers = alive.iter().filter(|a| **a).count();
        Ok(Outcome { failures, helpers, open })
    }

    /// An empty set of instances would make every claim hold.
    fn possible(&self, start: &Case) -> Result<(), Halt> {
        let mut z3 = self.solver()?;
        z3.reset()?;
        self.assume(&mut z3, &start.given, &mut HashSet::new())?;
        let verdict = z3.check(self.meter)?;
        self.solvers.lock().unwrap().push(z3);
        if verdict == Verdict::Unsat { Err(Halt::Failed("no parameters satisfy the model's constraints".into())) } else { Ok(()) }
    }

    fn cases(&mut self, pool: &[Guess], overflow: Overflow) -> Result<Vec<Case>, Halt> {
        let system = self.system;
        let mut out = Vec::new();
        for step in &system.transitions {
            let built = self.terms.len();
            let mut pre = system.state.clone();
            pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
            let mut given = step.when.clone();
            given.extend(&system.shape);
            for site in &step.sites {
                if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                    given.push(self.terms.not(site.when));
                }
            }
            let (mut claims, mut spilled) = (Vec::new(), Vec::new());
            for goal in self.goals {
                let c = claim(system, &mut self.terms, &step.next, Some(&pre), goal, Reading::Claim)?;
                claims.push(Some(self.exact(c, overflow, &mut given, &mut spilled)));
            }
            let mut roots: Vec<T> = claims.iter().flatten().copied().collect();
            roots.extend(&given);
            for v in view(&self.terms, &step.next).arrays.values() {
                roots.push(v.0);
            }
            let mut at: Vec<T> = self.terms.indexes(&roots).into_iter().filter(|t| self.terms.width(*t) == 64).collect();
            at.extend(system.state.slots.iter().map(|s| s.index));
            at.sort_unstable();
            at.dedup();
            at.truncate(40);
            let mut known = Vec::new();
            for goal in self.goals {
                known.push(if goal.step {
                    None
                } else {
                    Some(claim(system, &mut self.terms, &pre, None, goal, Reading::Assume(at.clone()))?.holds)
                });
            }
            let (before, after) = (view(&self.terms, &pre), view(&self.terms, &step.next));
            let terms = &mut self.terms;
            out.push(Case {
                given,
                before: pool.iter().map(|g| all_instances(terms, system, &before, g)).collect(),
                after: pool.iter().map(|g| all_instances(terms, system, &after, g)).collect(),
                claims,
                known,
                spilled,
            });
            self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
        }
        Ok(out)
    }

    /// A claim whose evaluation may overflow either assumes it does not, or must show it.
    fn exact(&mut self, claim: Claim, overflow: Overflow, given: &mut Vec<T>, spilled: &mut Vec<Site>) -> T {
        let mut all = vec![claim.holds];
        for site in claim.overflows {
            let fine = self.terms.not(site.when);
            match overflow {
                Overflow::Wraps => all.push(fine),
                Overflow::Excluded => {
                    given.push(fine);
                    spilled.push(site);
                }
            }
        }
        self.terms.and(&all)
    }

    fn start(&mut self, pool: &[Guess], overflow: Overflow) -> Result<Case, Halt> {
        let system = self.system;
        let mut given = system.shape.clone();
        given.extend(&system.starts);
        for site in &system.start_sites {
            given.push(self.terms.not(site.when));
        }
        let (mut claims, mut spilled) = (Vec::new(), Vec::new());
        for goal in self.goals {
            claims.push(if goal.step {
                None
            } else {
                let c = claim(system, &mut self.terms, &system.init, None, goal, Reading::Claim)?;
                Some(self.exact(c, overflow, &mut given, &mut spilled))
            });
        }
        let after = view(&self.terms, &system.init);
        let terms = &mut self.terms;
        Ok(Case {
            given,
            before: vec![None; pool.len()],
            after: pool.iter().map(|g| all_instances(terms, system, &after, g)).collect(),
            claims,
            known: vec![None; self.goals.len()],
            spilled,
        })
    }

    fn solver(&self) -> Result<Solver, Halt> {
        let spare = self.solvers.lock().unwrap().pop();
        spare.map_or_else(|| Solver::start(self.meter.guard()), Ok)
    }

    fn hypotheses(&self, case: &Case, given: Vec<T>, alive: &[bool], proving: &[bool]) -> Vec<T> {
        let mut out = given;
        for (k, before) in case.before.iter().enumerate() {
            if let (true, Some(before)) = (alive[k], before) {
                out.extend(before);
            }
        }
        for (g, known) in case.known.iter().enumerate() {
            if let (true, Some(known)) = (proving[g], known) {
                out.push(*known);
            }
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        out
    }

    fn assume(&self, z3: &mut Solver, all: &[T], declared: &mut HashSet<T>) -> Result<(), Halt> {
        let mut text = String::new();
        for t in all {
            self.terms.declare(*t, declared, &mut text);
            text.push_str(&format!("(assert {})\n", self.terms.text(*t)));
        }
        z3.send(&text)
    }

    fn refute(&self, z3: &mut Solver, any: &[T], declared: &mut HashSet<T>) -> Result<Verdict, Halt> {
        let mut text = String::new();
        for t in any {
            self.terms.declare(*t, declared, &mut text);
        }
        z3.send(&text)?;
        let parts: Vec<String> = any.iter().map(|t| format!("(not {})", self.terms.text(*t))).collect();
        z3.send(&format!("(push)\n(assert (or false {}))\n", parts.join(" ")))?;
        z3.check(self.meter)
    }

    /// The facts among `wanted` that `hypotheses` do not imply.
    fn unproved(&self, z3: &mut Solver, hypotheses: &[T], wanted: &[(usize, T)]) -> Result<BTreeSet<usize>, Halt> {
        let mut lost = BTreeSet::new();
        z3.reset()?;
        let mut declared = HashSet::new();
        self.assume(z3, hypotheses, &mut declared)?;
        let mut pending: VecDeque<Vec<(usize, T)>> = wanted.chunks(400).map(<[_]>::to_vec).collect();
        while let Some(mut batch) = pending.pop_front() {
            batch.retain(|(k, _)| !lost.contains(k));
            if batch.is_empty() {
                continue;
            }
            let terms: Vec<T> = batch.iter().map(|(_, t)| *t).collect();
            let verdict = self.refute(z3, &terms, &mut declared)?;
            match verdict {
                Verdict::Unsat => {}
                Verdict::Sat => {
                    let names: Vec<String> = terms.iter().map(|t| self.terms.text(*t)).collect();
                    let values = z3.values(&names)?;
                    let before = lost.len();
                    lost.extend(batch.iter().zip(&values).filter(|(_, v)| *v == "false").map(|((k, _), _)| *k));
                    if lost.len() == before {
                        lost.extend(batch.iter().map(|(k, _)| *k));
                    }
                    pending.push_front(batch);
                }
                Verdict::Unknown if batch.len() == 1 => {
                    lost.insert(batch[0].0);
                }
                Verdict::Unknown => {
                    let half = batch.split_off(batch.len() / 2);
                    pending.push_back(batch);
                    pending.push_back(half);
                }
            }
            z3.send("(pop)\n")?;
        }
        Ok(lost)
    }

    fn wanted(&self, case: &Case, alive: &[bool]) -> Vec<(usize, T)> {
        let mut out = Vec::new();
        for (k, after) in case.after.iter().enumerate() {
            if !alive[k] {
                continue;
            }
            for t in after.as_deref().unwrap_or_default() {
                let same = case.before[k].as_ref().is_some_and(|b| b.contains(t));
                if !same && self.terms.as_bool(*t) != Some(true) {
                    out.push((k, *t));
                }
            }
        }
        out
    }

    /// Drops guesses until those left hold at the start and across every step.
    fn settle(&mut self, start: &Case, cases: &[Case], alive: &mut [bool], proving: &[bool]) -> Result<(), Halt> {
        for case in cases.iter().chain([start]) {
            for (k, after) in case.after.iter().enumerate() {
                alive[k] &= after.is_some();
            }
        }
        for (k, before) in cases.iter().flat_map(|c| c.before.iter().enumerate()) {
            alive[k] &= before.is_some();
        }
        let mut all: Vec<&Case> = [start].into_iter().chain(cases).collect();
        loop {
            let next = AtomicUsize::new(0);
            let shared: &[bool] = alive;
            let this: &Self = self;
            let found: Vec<Result<BTreeSet<usize>, Halt>> = std::thread::scope(|scope| {
                let (all, next) = (&all, &next);
                let workers: Vec<_> = (0..WORKERS.min(all.len()))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut z3 = this.solver()?;
                            let mut lost = BTreeSet::new();
                            while let Some(case) = all.get(next.fetch_add(1, Relaxed)) {
                                let wanted = this.wanted(case, shared);
                                if !wanted.is_empty() {
                                    let hypotheses = this.hypotheses(case, case.given.clone(), shared, proving);
                                    lost.extend(this.unproved(&mut z3, &hypotheses, &wanted)?);
                                }
                            }
                            this.solvers.lock().unwrap().push(z3);
                            Ok(lost)
                        })
                    })
                    .collect();
                workers.into_iter().map(|w| w.join().unwrap_or_else(|_| Err(Halt::Failed("a proof worker panicked".into())))).collect()
            });
            let mut lost = BTreeSet::new();
            for part in found {
                lost.extend(part?);
            }
            if lost.is_empty() {
                return Ok(());
            }
            for &k in &lost {
                alive[k] = false;
            }
            all = cases.iter().filter(|case| lost.iter().any(|k| self.matters(case, *k))).collect();
        }
    }

    /// Whether the steps of `case` were checked with the help of guess `k`.
    fn matters(&self, case: &Case, k: usize) -> bool {
        case.before[k].iter().flatten().any(|t| self.terms.as_bool(*t) != Some(true))
    }

    fn broken(
        &mut self,
        start: &Case,
        cases: &[Case],
        alive: &[bool],
        proving: &[bool],
    ) -> Result<Vec<(usize, Failure)>, Halt> {
        let mut out: BTreeMap<usize, Failure> = BTreeMap::new();
        let mut z3 = self.solver()?;
        for (n, case) in [start].into_iter().chain(cases).enumerate() {
            let step = n.checked_sub(1).map(|k| &self.system.transitions[k]);
            let mut hypotheses = self.hypotheses(case, case.given.clone(), alive, proving);
            hypotheses.extend(self.wanted(case, alive).into_iter().map(|(_, t)| t));
            z3.reset()?;
            let mut declared = HashSet::new();
            self.assume(&mut z3, &hypotheses, &mut declared)?;
            for (g, goal) in self.goals.iter().enumerate() {
                let Some(t) = case.claims[g] else { continue };
                if !proving[g] || out.contains_key(&g) || self.terms.as_bool(t) == Some(true) {
                    continue;
                }
                let failure = match self.refute(&mut z3, &[t], &mut declared)? {
                    Verdict::Unsat => None,
                    Verdict::Unknown => {
                        Some(Failure { real: false, reason: format!("z3 gave up on it{}", self.during(step)), example: None, values: Vec::new() })
                    }
                    Verdict::Sat => {
                        let example = self.example(&mut z3, &mut declared, step)?;
                        let reason = match step {
                            None => "it does not hold in every initial state".to_owned(),
                            Some(_) if goal.step => format!("a step breaks it{}", self.during(step)),
                            Some(_) => format!("it is not inductive{}", self.during(step)),
                        };
                        Some(Failure { real: step.is_none(), reason, example: Some(example), values: Vec::new() })
                    }
                };
                z3.send("(pop)\n")?;
                if let Some(failure) = failure {
                    out.insert(g, failure);
                }
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(out.into_iter().collect())
    }

    fn during(&self, step: Option<&Transition>) -> String {
        let Some(step) = step else { return String::new() };
        let set = self.system.state.slots[step.slot].set;
        let at = &self.system.locations[set][step.from];
        format!(" across the step of `{}` at line {} (`{}`)", self.system.world.procs[set].name, at.line, at.text)
    }

    /// The model's state before the step, and what the step changed.
    fn example(&self, z3: &mut Solver, declared: &mut HashSet<T>, step: Option<&Transition>) -> Result<String, Halt> {
        let system = self.system;
        let before = if step.is_some() { &system.state } else { &system.init };
        let old = view(&self.terms, before);
        let mut rows: Vec<(String, T, Option<usize>)> = Vec::new();
        for (name, t, _) in &system.params {
            rows.push((format!("{name} ="), *t, None));
        }
        for (name, (t, _)) in &old.globals {
            rows.push((format!("{name} ="), *t, None));
        }
        for (k, slot) in before.slots.iter().enumerate() {
            let shape = &system.world.procs[slot.set];
            let who = shape.name.clone();
            rows.push((format!("\u{1}{who}"), slot.exists, Some(k)));
            rows.push(("\u{2}".into(), slot.index, Some(k)));
            rows.push(("\u{3}".into(), slot.pc, Some(k)));
            for (name, (t, _)) in old.slots[k].2.iter().filter(|(n, _)| !n.starts_with("__")) {
                rows.push((format!("{name} ="), *t, Some(k)));
            }
        }
        let mut asked: Vec<T> = rows.iter().map(|r| r.1).collect();
        let new = step.map(|s| view(&self.terms, &s.next));
        let mut changes = Vec::new();
        if let Some(new) = &new {
            for (name, (t, _)) in &new.globals {
                if old.globals.get(name).is_some_and(|o| o.0 != *t) {
                    changes.push(name.clone());
                    asked.push(*t);
                }
            }
        }
        let mut text = String::new();
        for t in &asked {
            self.terms.declare(*t, declared, &mut text);
        }
        z3.send(&text)?;
        if z3.check(self.meter)? != Verdict::Sat {
            return Ok("z3 lost the example".into());
        }
        let names: Vec<String> = asked.iter().map(|t| self.terms.text(*t)).collect();
        let values: Vec<String> = z3.values(&names)?.into_iter().map(|v| number(&v).map_or(v, |n| n.to_string())).collect();
        Ok(self.describe(&rows, &values, &changes, step))
    }

    fn describe(&self, rows: &[(String, T, Option<usize>)], values: &[String], changes: &[String], step: Option<&Transition>) -> String {
        let system = self.system;
        let mut shared = Vec::new();
        let mut procs: BTreeMap<usize, (bool, String, Vec<String>)> = BTreeMap::new();
        for ((label, t, slot), value) in rows.iter().zip(values) {
            let Some(k) = slot else {
                let value = if self.terms.sort(*t) == super::term::BOOL { truth(value) } else { value.clone() };
                shared.push(format!("{} {value}", label.replace(" is locked", ".locked")));
                continue;
            };
            let entry = procs.entry(*k).or_default();
            let set = system.state.slots[*k].set;
            match label.chars().next() {
                Some('\u{1}') => {
                    entry.0 = value == "1";
                    entry.1 = label[1..].to_owned();
                }
                Some('\u{2}') => {
                    if system.world.procs[set].symbolic || system.state.slots.iter().filter(|s| s.set == set).count() > 1 {
                        entry.1 = format!("{}[{value}]", entry.1);
                    }
                }
                Some('\u{3}') => {
                    let at: usize = value.parse().unwrap_or(usize::MAX);
                    let place = match system.locations[set].get(at) {
                        Some(l) => format!("line {} `{}`", l.line, l.text),
                        None if at == system.locations[set].len() => "done".into(),
                        None => "no real position".into(),
                    };
                    entry.1 = format!("{} at {place}", entry.1);
                }
                _ => {
                    let value = if self.terms.sort(*t) == super::term::BOOL { truth(value) } else { value.clone() };
                    entry.2.push(format!("{label} {value}"));
                }
            }
        }
        let mut lines = vec![format!("    shared: {}", if shared.is_empty() { "nothing".into() } else { shared.join(", ") })];
        for (k, (exists, place, locals)) in procs {
            if exists {
                let moves = if step.is_some_and(|s| s.slot == k) { "moves" } else { "waits" };
                let locals = if locals.is_empty() { String::new() } else { format!(" with {}", locals.join(", ")) };
                lines.push(format!("    {moves}: {place}{locals}"));
            }
        }
        if !changes.is_empty() {
            let new = &values[rows.len()..];
            let after: Vec<String> = changes.iter().zip(new).map(|(n, v)| format!("{} = {v}", n.replace(" is locked", ".locked"))).collect();
            lines.push(format!("    after:  {}", after.join(", ")));
        }
        lines.join("\n")
    }

    fn open(&mut self, start: &Case, cases: &[Case], alive: &[bool], proving: &[bool]) -> Result<BTreeSet<(u32, Kind)>, Halt> {
        let mut open: BTreeSet<(u32, Kind)> = BTreeSet::new();
        for site in &self.system.start_sites {
            open.insert((site.line, site.kind));
        }
        let mut z3 = self.solver()?;
        let system = self.system;
        let steps = system.transitions.iter().map(|s| (s.when.as_slice(), s.sites.as_slice()));
        for (case, (when, sites)) in [start].into_iter().chain(cases).zip([(system.starts.as_slice(), &[][..])].into_iter().chain(steps)) {
            if sites.is_empty() && case.spilled.is_empty() {
                continue;
            }
            let hypotheses = self.hypotheses(case, when.iter().chain(&system.shape).copied().collect(), alive, proving);
            z3.reset()?;
            let mut declared = HashSet::new();
            self.assume(&mut z3, &hypotheses, &mut declared)?;
            for site in sites.iter().chain(&case.spilled) {
                if open.contains(&(site.line, site.kind)) {
                    continue;
                }
                let safe = self.terms.not(site.when);
                match self.refute(&mut z3, &[safe], &mut declared) {
                    Ok(Verdict::Unsat) => {}
                    Ok(_) | Err(Halt::Work) => drop(open.insert((site.line, site.kind))),
                    Err(halt) => return Err(halt),
                }
                z3.send("(pop)\n")?;
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(open)
    }

    /// Runs small instances and discards every guess that a reached state contradicts.
    fn simulate(&mut self, pool: &mut Vec<Guess>, failures: &mut BTreeMap<usize, Failure>) -> Result<(), Halt> {
        let system = self.system;
        let now = view(&self.terms, &system.state);
        let mut facts: HashMap<Option<(usize, u64)>, Vec<Fact>> = HashMap::new();
        let mut kept = 0;
        pool.retain(|g| {
            let bare = Guess { who: g.who.clone(), at: vec![None; g.at.len()], atom: g.atom.clone() };
            let picks = instances(system, &g.who);
            let Some(all) = picks.iter().map(|p| stated(&mut self.terms, system, &now, &bare, p)).collect::<Option<Vec<T>>>() else {
                return false;
            };
            if all.iter().all(|t| self.terms.as_bool(*t) == Some(true)) {
                return false;
            }
            for (picked, holds) in picks.iter().zip(all) {
                let mut at = picked.iter().zip(&g.at).filter_map(|(slot, at)| Some((*slot, (*at)?)));
                let first = at.next();
                facts.entry(first).or_default().push(Fact { guess: kept, also: at.next(), holds });
            }
            kept += 1;
            true
        });
        let mut claims = Vec::new();
        for goal in self.goals {
            claims.push(if goal.step {
                None
            } else {
                let c = claim(system, &mut self.terms, &system.state, None, goal, Reading::Claim)?;
                let mut either: Vec<T> = c.overflows.iter().map(|s| s.when).collect();
                either.push(c.holds);
                Some(self.terms.or(&either))
            });
        }
        let leaves = |v: &View, state: &State| -> Vec<Option<T>> {
            let mut out: Vec<Option<T>> = Vec::new();
            out.extend(now.globals.keys().map(|k| v.globals.get(k).map(|l| l.0)));
            out.extend(now.arrays.keys().map(|k| v.arrays.get(k).map(|l| l.0)));
            for (k, slot) in now.slots.iter().enumerate() {
                out.push(Some(state.slots[k].pc));
                out.extend(slot.2.keys().map(|n| v.slots[k].2.get(n).map(|l| l.0)));
            }
            out
        };
        let vars = leaves(&now, &system.state);
        let first = leaves(&view(&self.terms, &system.init), &system.init);
        let steps: Vec<(&Transition, Vec<Option<T>>)> = system
            .transitions
            .iter()
            .chain(&system.mirrored)
            .map(|s| (s, leaves(&view(&self.terms, &s.next), &s.next)))
            .collect();
        let mut keep = vec![true; kept];
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut roll = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut spent = 0;
        for round in 0..8u64 {
            let mut fixed = Env::default();
            for (n, (_, t, given)) in system.params.iter().enumerate() {
                let v = match (round, given) {
                    (0, Some(v)) => *v,
                    _ => (round + n as u64) % 4 + 1,
                };
                fixed.insert(*t, Value::Word(v));
            }
            let mut pick = |sort: Sort| match sort {
                Sort::Scalar(Scalar::Bool) => Value::Word(roll() & 1),
                Sort::Scalar(_) => Value::Word(roll() % 4),
                Sort::Array(_) => Value::Words(BTreeMap::new(), roll() % 2),
            };
            let terms = &self.terms;
            let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
            for slot in &system.state.slots {
                let shape = &system.world.procs[slot.set];
                if shape.symbolic {
                    let (lo, hi) = (terms.value(shape.lo, &mut fixed, &mut pick).word(), terms.value(shape.hi, &mut fixed, &mut pick).word());
                    let k = counts.entry(slot.set).or_default();
                    fixed.insert(slot.index, Value::Word(lo.wrapping_add(*k)));
                    fixed.insert(slot.exists, Value::Word(u64::from(lo.wrapping_add(*k) < hi)));
                    *k += 1;
                }
            }
            let mut memo = fixed.clone();
            memo.extend(system.state.slots.iter().map(|s| (s.pc, Value::Word(0))));
            if system.shape.iter().any(|t| terms.value(*t, &mut memo, &mut pick).word() == 0) {
                continue;
            }
            let start: Vec<Option<Value>> =
                first.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut pick))).collect();
            let mut seen: HashSet<String> = HashSet::new();
            let mut queue = VecDeque::from([start]);
            let mut taken = 0;
            while !queue.is_empty() {
                let at = if taken % 3 == 0 { queue.len() - 1 } else { roll_index(taken, queue.len()) };
                let Some(state) = queue.remove(at) else { break };
                if !seen.insert(format!("{state:?}")) {
                    continue;
                }
                taken += 1;
                spent += 1;
                if taken > SIMULATED / 4 || spent > SIMULATED {
                    break;
                }
                let mut env = fixed.clone();
                for (var, v) in vars.iter().zip(&state) {
                    if let (Some(var), Some(v)) = (var, v) {
                        env.insert(*var, v.clone());
                    }
                }
                let places: Vec<u64> = system.state.slots.iter().map(|s| env.get(&s.pc).map_or(0, Value::word)).collect();
                let mut apply = |facts: Option<&Vec<Fact>>| {
                    for fact in facts.into_iter().flatten() {
                        let here = fact.also.is_none_or(|(slot, at)| places[slot] == at);
                        if keep[fact.guess] && here && terms.value(fact.holds, &mut env, &mut pick).word() == 0 {
                            keep[fact.guess] = false;
                        }
                    }
                };
                apply(facts.get(&None));
                for (slot, at) in places.iter().enumerate() {
                    apply(facts.get(&Some((slot, *at))));
                }
                for (g, t) in claims.iter().enumerate() {
                    if let (Some(t), false) = (t, failures.contains_key(&g)) {
                        if terms.value(*t, &mut env, &mut pick).word() == 0 {
                            let example = self.reached(&env);
                            let values = system.params.iter().map(|(name, t, _)| (name.clone(), fixed.get(t).map_or(0, Value::word))).collect();
                            let reason = "a run reaches a state that violates it".into();
                            failures.insert(g, Failure { real: true, reason, example: Some(example), values });
                        }
                    }
                }
                let mut work = env.len();
                for (step, after) in &steps {
                    for _ in 0..3 {
                        let mut here = env.clone();
                        let mut drew = false;
                        let mut choose = |s: Sort| {
                            drew = true;
                            pick(s)
                        };
                        let runs = step.when.iter().all(|t| terms.value(*t, &mut here, &mut choose).word() == 1)
                            && !step.sites.iter().any(|s| s.kind != Kind::Ghost && terms.value(s.when, &mut here, &mut choose).word() == 1);
                        if runs {
                            let next = after.iter().map(|t| t.map(|t| terms.value(t, &mut here, &mut choose))).collect();
                            queue.push_back(next);
                        }
                        work += here.len();
                        if !drew {
                            break;
                        }
                    }
                }
                self.meter.charge(work as u64)?;
            }
        }
        let mut k = 0;
        pool.retain(|_| {
            k += 1;
            keep[k - 1]
        });
        Ok(())
    }

    fn reached(&self, env: &Env) -> String {
        let system = self.system;
        let known = |t: T| match env.get(&t) {
            Some(v) => v.word().to_string(),
            None => self.terms.as_bv(t).map_or_else(|| "?".into(), |v| v.to_string()),
        };
        let now = view(&self.terms, &system.state);
        let mut rows = Vec::new();
        let mut values = Vec::new();
        for (name, t, _) in &system.params {
            rows.push((format!("{name} ="), *t, None));
            values.push(known(*t));
        }
        for (name, (t, _)) in &now.globals {
            rows.push((format!("{name} ="), *t, None));
            values.push(known(*t));
        }
        for (k, slot) in system.state.slots.iter().enumerate() {
            rows.push((format!("\u{1}{}", system.world.procs[slot.set].name), slot.exists, Some(k)));
            values.push(if self.terms.as_bool(slot.exists) == Some(true) { "1".into() } else { known(slot.exists) });
            rows.push(("\u{2}".into(), slot.index, Some(k)));
            values.push(known(slot.index));
            rows.push(("\u{3}".into(), slot.pc, Some(k)));
            values.push(known(slot.pc));
            for (name, (t, _)) in now.slots[k].2.iter().filter(|(n, _)| !n.starts_with("__")) {
                rows.push((format!("{name} ="), *t, Some(k)));
                values.push(known(*t));
            }
        }
        self.describe(&rows, &values, &[], None)
    }
}

fn roll_index(n: usize, len: usize) -> usize {
    n.wrapping_mul(2_654_435_761) % len
}

fn truth(value: &str) -> String {
    match value {
        "1" => "true".into(),
        "0" => "false".into(),
        other => other.into(),
    }
}
