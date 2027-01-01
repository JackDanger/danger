//! Finds an inductive strengthening of the claims and certifies it.
//!
//! Every helper fact is a guess, from [`plain`], from [`directed`] or given. Small real runs refute
//! most wrong ones, and the solver then discards each that a step from a state satisfying the rest
//! can break. Only a round in which every remaining fact is `unsat` to break, from exactly those
//! facts, ends the search.

mod ahead;
mod ask;
mod builtin;
mod demands;
mod directed;
mod each;
mod eventual;
mod measured;
mod messages;
mod numbers;
pub(crate) mod plain;
mod pump;
mod relevance;
mod rows;
mod states;
mod timed;
mod topmost;
mod walk;

pub use ask::parts;
use states::States;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

pub use self::builtin::{breaks, Builtin, Gap, Id};
use self::demands::Demand;
use super::cover::{Cover, Implied, Stated};
use super::eval::{Eval, Kind, Offered, Reached, Reading, Site, State, Val};
use super::facts::{cell_choices, choices, view, watched, Atom, Cells, Fact, Keys, Order, Reader, Row, Told, View, Word, OWN};
use super::mail::{group, Seen};
use super::saved::reduce::{self, Kept, Written};
use super::saved::run::{self, Run};
use super::saved::stuck::{self, Stuck};
use super::saved::trail;
use super::saved::written::{self, Names};
use super::saved;
use super::solver::{Alone, number, Ask, Halt, Meter, Solver, Verdict};
use super::steps::witness::Side;
use super::steps::{System, Transition};
use super::syntax::{expression, Expr, ExprKind, Result as Parsed};
use super::term::{Env, Known, Map, Memo, Scalar, Set, Sort, Terms, Value, T};
use crate::ast::Tokens;
use crate::lexer::Token;
use crate::messages::How;

/// Up to this many guesses about a program with messages, those that nobody takes for granted are tried
/// for the built-in claims too.
const EVERY: usize = 1500;
const WORKERS: usize = 4;
/// How many members that one assumption says exist a claim may try as what it asks for.
const WITNESSES: usize = 8;
/// The messages of one kind that a real run looks at in one state.
const ENTRIES: usize = 8;
/// The most messages of one kind, or elements of one set, at which a step uses a hypothesis.
const KEYS: usize = 24;
/// How often the messages that the hypotheses name may name more.
const NAMED: usize = 3;
/// The work of building one term, in the solver's units.
const BUILT: u64 = 10;
/// The array cells at which a quantified fact is read in a real run.
const CELLS: u64 = 4;
/// How far the walks go that a cheap first attempt and a search take.
const FEW: usize = 24_000;
/// The places of a fact by which the states that may contradict it are looked up.
const LOOKED_UP: usize = 2;
const MANY: usize = 60_000;
/// The values of a word that tells cases apart. A word that takes more counts something.
const KINDS: usize = 6;
/// The cells that one fact may quantify over.
const QUANTIFIED: usize = 1;
/// The shared leaves worth relating to each other one by one.
const PAIRED: usize = 24;

fn words(row: &Row) -> Option<T> {
    if let Cells::Words { words, .. } = row.cells { Some(words) } else { None }
}

/// Collects every term inside `v`.
pub(super) fn val_terms(v: &Val, out: &mut Vec<T>) {
    match v {
        Val::Bool(t) | Val::Int { t, .. } | Val::MathInt(t) | Val::Map(t) => out.push(*t),
        Val::Words { len, words, .. } | Val::Slice { len, words, .. } => out.extend([*len, *words]),
        Val::Set { map, .. } => out.push(*map),
        Val::Pid { set, index } => out.extend([*set, *index]),
        Val::Option { some, inner } => {
            out.push(*some);
            val_terms(inner, out);
        }
        Val::Result { ok, good, bad } => {
            out.push(*ok);
            val_terms(good, out);
            val_terms(bad, out);
        }
        Val::Range(a, b, _) => {
            val_terms(a, out);
            val_terms(b, out);
        }
        Val::Struct(_, fields) => fields.values().for_each(|v| val_terms(v, out)),
        Val::Array(items) | Val::Tuple(items) => items.iter().for_each(|v| val_terms(v, out)),
        Val::Enum { tag, cases, .. } => {
            out.push(*tag);
            cases.iter().for_each(|v| val_terms(v, out));
        }
        Val::Lits(all, _) => out.extend(all.iter().map(|(t, _)| *t)),
        Val::Ref(all) => out.extend(all.iter().map(|(t, _)| *t)),
        Val::Ptr { offset, .. } => out.push(*offset),
        Val::Unit | Val::Never | Val::Lit(..) | Val::Procs(_) | Val::Proc(_) | Val::Seq(_) | Val::Opaque(_) => {}
    }
}

/// The leaf terms of `base` whose state entries differ in `next`.
fn step_writes(terms: &Terms, base: &State, next: &State) -> Option<Set> {
    if base.slots.len() != next.slots.len() || base.globals.len() != next.globals.len() {
        return None;
    }
    let mut raw = Vec::new();
    for (name, v0) in &base.globals {
        let v1 = next.globals.get(name)?;
        if v0 != v1 {
            val_terms(v0, &mut raw);
        }
    }
    for (s0, s1) in base.slots.iter().zip(&next.slots) {
        if s0.locals.len() != s1.locals.len() {
            return None;
        }
        if s0.pc != s1.pc {
            raw.push(s0.pc);
        }
        if s0.index != s1.index {
            raw.push(s0.index);
        }
        if s0.exists != s1.exists {
            raw.push(s0.exists);
        }
        for (name, v0) in &s0.locals {
            let v1 = s1.locals.get(name)?;
            if v0 != v1 {
                val_terms(v0, &mut raw);
            }
        }
    }
    let mut out = Set::default();
    for t in raw {
        out.extend(terms.free(t));
    }
    Some(out)
}

fn all_instances(terms: &mut Terms, system: &System<'_>, view: &View, fact: &Fact, at: &[T]) -> Option<Vec<T>> {
    let mut out = Vec::new();
    let each: Vec<T> = match fact.cells.first().filter(|a| !a.starts_with(OWN)).map(|a| view.arrays.get(a).map(|row| &row.cells)) {
        Some(None) => return None,
        Some(Some(Cells::Parts(parts))) => (0..parts.len() as u64).map(|k| terms.bv(64, k)).collect(),
        _ => at.to_vec(),
    };
    for picked in choices(system, &fact.who) {
        for cells in cell_choices(fact.cells.len(), &each) {
            out.push(Reader { system, view, picked: &picked, cells: &cells, told: None }.fact(terms, fact)?);
        }
    }
    Some(out)
}

/// What `fact` must show after a step, or of the initial state if nothing is `before`.
fn shown(terms: &mut Terms, system: &System<'_>, before: Option<&View>, after: (&View, &State), fact: &Fact, fresh: &[T], keys: &Keys) -> Option<Vec<T>> {
    match (Cover::of(fact), before) {
        (None, _) => instances(terms, system, after, fact, fresh, keys),
        (Some(cover), None) => Some(vec![cover.at(terms, system, after.0, fresh[0])?]),
        (Some(cover), Some(before)) => Some(vec![cover.kept(terms, system, before, after.0, fresh[0])?]),
    }
}

/// Every instance of a fact at the cells `at` and the messages in `keys`.
fn instances(terms: &mut Terms, system: &System<'_>, (view, state): (&View, &State), fact: &Fact, at: &[T], keys: &Keys) -> Option<Vec<T>> {
    let Some(said) = &fact.said else { return all_instances(terms, system, view, fact, at) };
    let mut out = Vec::new();
    for picked in choices(system, &fact.who) {
        for key in said.among(keys) {
            let told = Some(Told { state, family: said.family, key });
            out.push(Reader { system, view, picked: &picked, cells: &[], told }.fact(terms, fact)?);
        }
    }
    Some(out)
}

/// Adds the messages and set elements that some term below `roots` reads.
fn named(terms: &Terms, groups: &BTreeMap<T, String>, roots: &[T], out: &mut Keys) -> bool {
    let found = terms.keys(roots);
    named_from(found.iter().map(|(m, k)| (*m, k.as_slice())), groups, out)
}

fn named_from<'a>(reads: impl Iterator<Item = (T, &'a [T])>, groups: &BTreeMap<T, String>, out: &mut Keys) -> bool {
    let mut grew = false;
    for (map, key) in reads {
        let Some(group) = groups.get(&map) else { continue };
        let keys = out.entry(group.clone()).or_default();
        if keys.len() < KEYS && !keys.iter().any(|k| k.as_slice() == key) {
            keys.push(key.to_vec());
            grew = true;
        }
    }
    grew
}

fn merge_sorted_keys<'a>(a: &'a [(T, T, Vec<T>)], b: &'a [(T, T, Vec<T>)]) -> Vec<(T, &'a [T])> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].0.cmp(&b[j].0) {
            std::cmp::Ordering::Less => {
                out.push((a[i].1, a[i].2.as_slice()));
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push((b[j].1, b[j].2.as_slice()));
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push((a[i].1, a[i].2.as_slice()));
                i += 1;
                j += 1;
            }
        }
    }
    for (_, map, key) in &a[i..] {
        out.push((*map, key.as_slice()));
    }
    for (_, map, key) in &b[j..] {
        out.push((*map, key.as_slice()));
    }
    out
}

#[derive(Clone, Copy, Debug)]
pub struct Goal<'a> {
    pub name: &'a str,
    pub line: u32,
    pub expr: &'a Tokens,
    /// A step obligation, which reads the previous state as `old`.
    pub step: bool,
    /// A saved or suggested fact. It must be proved like a claim, may assume nothing of its own
    /// arithmetic, and is dropped where it has no meaning.
    pub helper: bool,
    /// Proved before the goals after it, which may use it.
    pub lemma: bool,
    /// Proved by an earlier run of the same program (`--assume`): a hypothesis like the others,
    /// with the same reading of its arithmetic, that this run does not prove again.
    pub given: bool,
    /// The only claims that its proof may use beside itself and the helper facts, if it says so.
    pub by: Option<&'a [String]>,
    /// `lemma NAME self: pre all: ..;`: its pre-state is the whole invariant set, not only the
    /// claims declared above it.
    pub pre_all: bool,
}

impl Goal<'_> {
    /// Whether its proof may use `other`.
    pub fn may_use(&self, other: &Goal<'_>) -> bool {
        other.helper || other.name == self.name || self.by.is_none_or(|by| by.iter().any(|n| n == other.name))
    }
}

#[derive(Clone, Debug)]
pub struct Failure {
    /// How many goals had already failed and could not be assumed when this one did, in rounds.
    pub round: usize,
    /// Some run of the program does this.
    pub real: bool,
    /// The proof's own steps reach it from an initial state: no helper fact can help.
    pub reached: bool,
    pub reason: String,
    pub example: Option<String>,
    /// The values of the params in `example`, for a run that a walk took.
    pub values: Vec<(String, u64)>,
    /// The processes that take the steps of that run, in order.
    pub movers: Vec<String>,
    /// The step that the proof cannot rule out.
    pub stuck: Option<Stuck>,
    /// Typed cause when Z3 gave up or spent its work limit.
    pub cause: Option<danger_rt::claims::Cause>,
    /// Declared lemmas that are false in this failure's counterexample state.
    pub contradicted_lemmas: Vec<String>,
}

impl Failure {
    /// Of a claim that is not tried, and so cannot be assumed.
    pub fn untried() -> Failure {
        Failure { round: 0, real: false, reached: false, reason: "not tried".into(), example: None, values: Vec::new(), movers: Vec::new(), stuck: None, cause: None, contradicted_lemmas: Vec::new() }
    }
}

pub struct Outcome {
    pub failures: BTreeMap<usize, Failure>,
    pub helpers: Vec<Fact>,
    /// Places the proof does not show to be free of an overflow or panic.
    pub open: BTreeSet<(u32, Kind)>,
    /// The facts that prove the claims, for a plan that reduces them.
    pub facts: Option<Written>,
    /// What a [`Source::Witnessed`] attempt says of the claims that every program makes.
    pub builtins: Vec<Builtin>,
}

/// How often to look for claims that need all lemmas before the check itself, which finds any that are left.
const WIDER: usize = 3;

#[derive(Clone, Default)]
pub struct Case {
    pub given: Vec<T>,
    /// How many of `given` say nothing about the claims.
    own: usize,
    pub before: Vec<Option<Vec<T>>>,
    pub after: Vec<Option<Vec<T>>>,
    pub claims: Vec<Option<T>>,
    /// What a fact, or a goal, that counts says of the state after once it is shown.
    pub counts: Vec<Option<T>>,
    pub tallies: Vec<Option<T>>,
    /// For each goal that counts, what stands for a fact that says more than it does.
    pub implied: Vec<Option<Implied>>,
    /// The claims at the state before, as hypotheses.
    pub known: Vec<Option<T>>,
    /// What each claim is judged against, where messages are in play.
    focus: Vec<Option<Lens>>,
    /// The arbitrary values of each claim's quantifiers, and whether it must be read again at more
    /// messages than the step names.
    chosen: Vec<Chosen>,
    /// What holds of every network, whatever the program.
    pub network: Vec<T>,
    pub keys: Keys,
    /// The overflows inside the claims themselves that the case assumes away.
    pub spilled: Vec<Site>,
    /// The same before the step, for claims that say nothing of some elements after it.
    presumed: Vec<Site>,
    /// The array cells at which quantified facts are assumed. The last are arbitrary.
    pub at: Vec<T>,
    /// Where evaluating a step obligation, given by its number, may overflow or panic.
    risky: Vec<(usize, Site)>,
    /// What may follow for the counts, if the hypotheses rule something out for every process.
    sides: Vec<Vec<Side>>,
    /// Those of them that the hypotheses do not rule out. Fewer hypotheses never will.
    denied: BTreeSet<Side>,
    /// What does follow for them under the hypotheses that are left.
    pub settled: Vec<Side>,
    /// What `sides` are judged against, where messages are in play: nothing of the state after.
    pub aside: Option<Lens>,
}

impl Case {
    /// A question about one state, with no step after it.
    fn asking(goals: usize, given: Vec<T>, known: Vec<Option<T>>, at: Vec<T>) -> Case {
        let none = || vec![None; goals];
        Case {
            own: given.len(),
            given,
            before: Vec::new(),
            after: Vec::new(),
            claims: none(),
            counts: none(),
            tallies: none(),
            implied: (0..goals).map(|_| None).collect(),
            known,
            focus: (0..goals).map(|_| None).collect(),
            chosen: Vec::new(),
            network: Vec::new(),
            keys: Keys::new(),
            spilled: Vec::new(),
            presumed: Vec::new(),
            at,
            risky: Vec::new(),
            sides: Vec::new(),
            denied: BTreeSet::new(),
            settled: Vec::new(),
            aside: None,
        }
    }
}

/// The arbitrary values at which a claim was read after a step, and whether it was read only at some
/// messages, or at some members of a range.
#[derive(Clone)]
struct Chosen {
    skolems: Vec<T>,
    partial: bool,
    sought: bool,
}

/// The constants that a claim reads and where it may overflow, unless each step has to read it again.
type GoalReads = Option<(Set, Vec<Site>)>;

struct CaseCtx<'a> {
    pool: &'a [Fact],
    pool_families: &'a BTreeSet<usize>,
    goal_reads: &'a [GoalReads],
    skip_given: &'a [bool],
    groups: &'a BTreeMap<T, String>,
}

/// What a look at the claims of one step adds to its case.
struct Focused {
    lenses: Vec<Option<Lens>>,
    given: Vec<T>,
    spilled: Vec<Site>,
    presumed: Vec<Site>,
}

/// The hypotheses about a step, read at the few messages that one claim and the step speak of.
#[derive(Clone)]
pub struct Lens {
    keys: Keys,
    pub claim: Option<T>,
    pub known: Vec<Option<T>>,
    /// The lemmas before the claim, after the step.
    pub stated: Vec<Option<T>>,
    /// The instances before and after the step of each guess that speaks of messages.
    pub said: Vec<(usize, Vec<T>)>,
    pub network: Vec<T>,
}

/// What the claims say before a step, and with them the network. Where the evaluation of a claim, by
/// its place among the goals, overflows there, the run has overflowed already.
struct Assumed {
    known: Vec<Option<T>>,
    /// What they say exists.
    members: Vec<T>,
    network: Vec<T>,
    spilled: Vec<(usize, Site)>,
}

/// A message that a stuck step may involve.
struct Letter {
    family: usize,
    there: T,
    waiting: Option<T>,
    key: Vec<T>,
}

/// What a claim says of `state`, and where evaluating it overflows.
#[derive(Clone)]
pub struct Claim {
    pub holds: T,
    /// Those that a proof must rule out or assume away.
    pub overflows: Vec<Site>,
    /// Those after which it already says nothing.
    pub spared: Vec<Site>,
    /// The arbitrary values of its quantifiers, and whether it says that something exists in a
    /// range. Those of an assumption are the ones that it says exist.
    pub skolems: Vec<T>,
    pub sought: bool,
    /// For a [`Reading::Seen`], the members at which its `exists` was read, and whether each one does.
    pub tried: Vec<Member>,
    /// The same of processes, of which there may be more than have slots.
    unshown: bool,
    /// For the same, whether it leaves open how a search ends that may end either way.
    unsettled: bool,
    pub partial: bool,
    pub panics: Vec<Site>,
    /// The messages at which it was read, of each group that it asks for.
    pub read: Vec<(String, Vec<Vec<T>>)>,
    /// Whether evaluation read the `known` cell list inside `Reading::Assume(known)`.
    pub used_cells: bool,
}

impl Claim {
    /// Whether a reading at `keys` would find the same messages.
    fn at(&self, keys: &Keys) -> bool {
        self.read.iter().all(|(group, read)| keys.get(group).map_or(&[][..], Vec::as_slice) == read.as_slice())
    }
}

/// The messages at which a claim is read, and the values of its quantifiers from an earlier reading.
pub type At<'a> = (&'a Keys, &'a [T]);

/// `on` is a state, and for a step the one before it.
pub fn claim(system: &System<'_>, terms: &mut Terms, on: (&State, Option<&State>), goal: &Goal<'_>, reading: Reading, overflow: Overflow, at: At<'_>) -> Parsed<Claim> {
    claim_in(&system.world, &system.state, terms, on, goal, reading, overflow, at)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn claim_in(
    world: &super::eval::World,
    state: &State,
    terms: &mut Terms,
    on: (&State, Option<&State>),
    goal: &Goal<'_>,
    reading: Reading,
    overflow: Overflow,
    (keys, again): At<'_>,
) -> Parsed<Claim> {
    let mut e = Eval::new(world, terms, on.0.clone());
    e.old = on.1.cloned();
    e.reading = reading;
    e.known = Offered::new(keys);
    e.again = again.iter().copied().collect();
    let assumed = matches!(e.reading, Reading::Assume(_));
    e.lenient = !assumed && !goal.helper && overflow == Overflow::Excluded && quantifiers_in(world, state, goal) > 0;
    let v = e.predicate(goal.expr, goal.line)?;
    let mut holds = e.truth(v, goal.line)?;
    let mut unsettled = false;
    if !e.facts.is_empty() {
        let given = std::mem::take(&mut e.facts);
        let given = e.terms.and(&given);
        holds = if assumed { e.terms.and(&[given, holds]) } else { e.terms.implies(given, holds) };
        e.sought = true;
        unsettled = matches!(e.reading, Reading::Seen);
        e.partial |= unsettled;
    }
    let (mut overflows, mut panics): (Vec<Site>, Vec<Site>) =
        std::mem::take(&mut e.sites).into_iter().partition(|s| s.kind == Kind::Overflow);
    let mut spared = std::mem::take(&mut e.spared);
    let (over, fails): (Vec<Site>, Vec<Site>) = std::mem::take(&mut e.risks).into_iter().partition(|s| s.kind == Kind::Overflow);
    if !assumed {
        if e.lenient { spared.extend(over) } else { overflows.extend(over) }
        panics.extend(fails);
    }
    let mut all = vec![holds];
    if !assumed || flat_in(world, state, goal) {
        for s in &panics {
            all.push(e.terms.not(s.when));
        }
    }
    let (skolems, sought, partial, read) = (std::mem::take(&mut e.skolems), e.sought, e.partial, std::mem::take(&mut e.known).read());
    let (tried, unshown, used_cells) = (std::mem::take(&mut e.tried), e.unshown, e.used_cells);
    Ok(Claim { holds: e.terms.and(&all), overflows, spared, panics, skolems, sought, tried, unshown, unsettled, partial, read, used_cells })
}

fn quantifiers(system: &System<'_>, goal: &Goal<'_>) -> usize {
    quantifiers_in(&system.world, &system.state, goal)
}

fn quantifiers_in(world: &super::eval::World, state: &State, goal: &Goal<'_>) -> usize {
    let sets = state.globals.values().any(|v| matches!(v, Val::Set { .. }));
    let approximate = |word: &str| matches!(word, "forall" | "exists" | "all" | "any") || sets && matches!(word, "len" | "count" | "is_empty");
    let count = |tokens: &[Token]| tokens.iter().filter(|t| approximate(&t.text)).count();
    let functions = &world.functions;
    let calls = goal.expr.iter().any(|t| functions.contains_key(&t.text)) && functions.values().any(|f| count(&f.body) > 0);
    count(goal.expr) + usize::from(calls)
}

/// Whether every quantifier of `goal` is a `forall` that must be true for the goal to be. Then a true
/// goal evaluates each member of each range. Any other may stop before a member whose evaluation
/// fails, so that none does is no part of what the goal says.
fn flat_in(world: &super::eval::World, state: &State, goal: &Goal<'_>) -> bool {
    fn needed(e: &Expr) -> usize {
        match &*e.kind {
            ExprKind::Binary(op, a, b) if op == "&&" => needed(a) + needed(b),
            ExprKind::Block(b) if b.stmts.is_empty() => b.value.as_ref().map_or(0, needed),
            ExprKind::Method(_, name, args) if name == "all" => match args.first().map(|a| &*a.kind) {
                Some(ExprKind::Closure(_, body)) => 1 + needed(body),
                _ => 0,
            },
            ExprKind::Macro(name, tokens) if name == super::mail::MACRO => match super::mail::known_asked(tokens, e.line).as_ref().as_ref().filter(|a| a.how == How::Forall) {
                Some(asked) => 1 + super::syntax::known_expression(&asked.body, e.line).map_or(0, |body| needed(&body)),
                None => 0,
            },
            _ => 0,
        }
    }
    let all = quantifiers_in(world, state, goal);
    all == 0 || expression(goal.expr, goal.line).is_ok_and(|e| needed(&e) == all)
}

/// The guesses left that no other one left implies.
fn standing(alive: &[bool], covers: &[Vec<usize>]) -> Vec<bool> {
    (0..alive.len()).map(|k| alive[k] && !covers.get(k).is_some_and(|by| by.iter().any(|by| alive[*by]))).collect()
}

/// Whether each step can read `goal`, at any message, any member of a set and any index. [`meaning`] reads it at none.
pub fn is_readable(system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>) -> bool {
    let world = &system.world;
    let mut any = world.mail.any_messages(world, terms);
    for v in system.state.globals.values() {
        if let Val::Set { name, key, .. } = v {
            let member = super::mail::scalars(world, key).into_iter().flatten().map(|s| terms.fresh("member", Sort::Scalar(s))).collect();
            any.insert(name.clone(), vec![member]);
        }
    }
    let at = vec![terms.fresh("some index", Sort::Scalar(Scalar::Bv(64)))];
    [Reading::Claim(Vec::new()), Reading::Assume(at)].into_iter().all(|reading| claim(system, terms, (&system.state, None), goal, reading, Overflow::Excluded, (&any, &[])).is_ok())
}

/// Why `goal` says nothing about the states of `system`.
pub fn meaning(system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>) -> Result<(), String> {
    for state in [&system.state, &system.init] {
        claim(system, terms, (state, None), goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).map_err(|r| r.what)?;
    }
    claim(system, terms, (&system.state, None), goal, Reading::Assume(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).map(drop).map_err(|r| r.what)
}

/// A real run to a state that contradicts `goal`, if a small one does, or a long one within what `far` has left.
pub fn contradicted(system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>, far: Option<&Meter>) -> Option<Run> {
    let says = claim(system, terms, (&system.state, None), goal, Reading::Seen, Overflow::Wraps, (&Keys::new(), &[])).ok().filter(|c| !c.partial)?;
    let mut either: Vec<T> = says.overflows.iter().map(|s| s.when).collect();
    either.push(says.holds);
    let fine = terms.or(&either);
    let bad = terms.not(fine);
    let names = Names::new(system);
    match far {
        Some(most) => run::reach_far(terms, system, &names, bad, most),
        None => run::reach(terms, system, &names, bad),
    }
}

impl Case {
    /// What the proof of claim `g` read in place of the claims, the facts and the network at large.
    pub fn lens(&self, g: usize) -> Option<&Lens> {
        self.focus.get(g)?.as_ref()
    }

    /// What fact `k` says of the state after, once it is shown.
    pub fn says(&self, k: usize) -> &[T] {
        match &self.counts[k] {
            Some(count) => std::slice::from_ref(count),
            None => self.after[k].as_deref().unwrap_or_default(),
        }
    }
}

/// A member of a short range that a claim tries: its name, which one, and whether it would do.
type Member = (String, u64, T);

pub struct Search<'s, 'a> {
    pub system: &'s System<'a>,
    pub terms: Terms,
    pub goals: &'s [Goal<'s>],
    pub meter: &'s Meter,
    names: Names,
    pub solvers: Mutex<Vec<Solver>>,
    /// The goals that say processes hold every number of a range.
    covers: Vec<Option<Stated>>,
    /// Whether a claim says that something exists in a range, so that the locals that name cells
    /// matter even where the program no longer reads them.
    seeks: bool,
    /// States of small real runs.
    reached: States,
    /// One arbitrary message of each kind.
    generic: Keys,
    /// The words that a walk cannot follow.
    unknown: Set,
    /// The hypotheses that sufficed for a claim, by the place of the step and of the claim.
    pub rested: BTreeMap<(usize, usize), Vec<T>>,
    /// What the goals said lately as hypotheses.
    heard: Vec<Heard>,
    /// Kept where facts are chosen for a file.
    leans: Option<Leans>,
    lessons: ask::Lessons,
    /// Look for the least that each costly question needs, since a file will say it.
    trims: bool,
    /// Whether claims that take more than a little work are asked about over integers. The facts to save are chosen among those that a
    /// question gathered, and a proof over integers rests on fewer than there are to choose from.
    integral: bool,
    /// Ask about these claims alone. The others count as proved, so an attempt with this proves nothing.
    only: Option<BTreeSet<usize>>,
    prints: super::term::prints::Prints,
    foretold: Foretold,
    foretold_open: Option<ahead::OpenAhead>,
    mail_wraps: bool,
}

/// What the attempt goes on to ask once all claims hold, where the file that it follows says that they do.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Foretold {
    /// The file says nothing.
    #[default]
    Nothing,
    Lines,
    Builtins {
        deadlock: bool,
    },
}

/// The facts on which the absence of each panic and overflow rests, in a program with messages.
#[derive(Default)]
struct Leans {
    /// Which fact each hypothesis comes from, if nothing else says it.
    of: HashMap<T, usize>,
    on: BTreeSet<usize>,
}

/// Step-invariant context hoisted across all goals inside [`Search::focus`].
struct FocusStep<'a> {
    pre: State,
    before: View,
    after: View,
    groups: &'a BTreeMap<T, String>,
    counts: Vec<Option<T>>,
    base_keys: Keys,
    kept: Vec<T>,
}

/// The goals as hypotheses of one state. The questions of a step read them again and again at the
/// same cells and messages.
struct Heard {
    state: State,
    overflow: Overflow,
    /// Per goal index, cached `(cells, claim)` readings.
    goals: Vec<Vec<(Vec<T>, Claim)>>,
    consistent: HashMap<Keys, Vec<T>>,
    balanced: HashMap<Vec<usize>, Vec<T>>,
    genuine: HashMap<(usize, Vec<T>), Vec<T>>,
}

/// Which claims are read as hypotheses.
#[derive(Clone, Copy)]
pub(super) enum Among {
    All,
    /// All but the lemmas after this one.
    Upto(usize),
    /// Those that the proof of this one may use.
    Of(usize),
}

impl Among {
    fn has(self, goals: &[Goal<'_>], g: usize) -> bool {
        match self {
            Among::All => true,
            Among::Upto(last) => g <= last || !goals[g].lemma,
            Among::Of(claim) => goals[claim].may_use(&goals[g]),
        }
    }
}

/// How many states are kept so `pre`, `step.next`, and global state do not evict each other.
const HEARD: usize = 32;

/// Where an attempt gets its helper facts. The solver proves them in any case.
#[derive(Clone, Debug)]
pub enum Source {
    /// Every plain fact that small runs do not refute.
    Plain,
    /// Facts worked back from where one of these claims that every program makes may fail, given
    /// the plain facts already proved. Nothing is proved here.
    Demanded(BTreeSet<Id>, Vec<Fact>),
    /// What a reader of a program with mailboxes takes for granted: what each process has not done
    /// yet at each place, and that a message is received once. The lemmas say the rest, and help to
    /// prove these facts only if told to.
    Outline { helped: bool },
    /// The same without the lemmas' help, and these facts, to see whether one of these claims fails even so. Nothing
    /// is proved here. Either looks for facts itself as well, or takes these for granted without a look.
    Doubted { few: Vec<usize>, facts: Vec<Fact>, looks: bool },
    /// From the states in which a step breaks a claim, one after the other.
    Search,
    /// The linear relations and remainders that the states of small runs meet, or those with bounds
    /// and the plain ones.
    Measured { all: bool },
    /// These.
    Given(Vec<Fact>),
    /// These, and the pointwise guesses the claims' own words ask for: what holds at each place a
    /// record passes through, and what one element of a small array holds. An attempt from given
    /// facts alone is small enough to settle; the plain pool that would say these is not. Every
    /// guess relates an element only to scalars and to the same place of the other arrays — what
    /// relates one element to another is for the linear facts read off runs.
    Pointwise(Vec<Fact>),
    /// These, plain ones, and how late every place is, for a claim that counts steps. It also needs that
    /// some process can step while the count runs.
    Timed(Vec<Fact>),
    /// These, plain ones, and what the witnesses say, for a promise with no bound. The attempt also looks
    /// for a measure of what is left to do.
    Eventual { facts: Vec<Fact>, lean: bool },
    /// These, plain ones, and what the witnesses in the system say. The attempt also decides the
    /// claims that every program makes, for at most this many processes in each set.
    /// Last come the plain guesses that a [`Source::Sifted`] attempt over the same model proved, if one did.
    Witnessed(Vec<Fact>, Option<u64>, Option<Vec<Fact>>),
    /// Fast check of the built-in claims using only the given facts and proved invariants/lemmas,
    /// without generating `plain::guesses`. Only these of them are looked at.
    Checked(Vec<Fact>, Option<u64>, BTreeSet<Id>),
    /// The plain guesses about a program with mailboxes that hold with no claim's help, and nothing
    /// more. With arithmetic that wraps they hold in every run, so also in those up to an overflow
    /// and in those of few processes.
    Sifted,
}

impl Source {
    /// What a trace calls it.
    pub fn name(&self) -> &'static str {
        match self {
            Source::Plain => "with plain guesses",
            Source::Demanded(..) => "worked back from a built-in claim",
            Source::Outline { .. } => "with an outline",
            Source::Doubted { looks: true, .. } => "with an outline at a few claims",
            Source::Doubted { .. } => "at a few claims with facts taken for granted",
            Source::Given(_) => "with given facts",
            Source::Pointwise(_) => "with given and pointwise facts",
            Source::Timed(_) => "with a deadline",
            Source::Sifted => "at the guesses alone",
            Source::Witnessed(..) => "at the built-in claims",
            Source::Checked(..) => "at the built-in claims with given facts",
            Source::Eventual { .. } => "at an answer",
            Source::Measured { .. } => "with facts read off runs",
            Source::Search => "worked back from the claims",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub source: Source,
    /// Look for the few facts that suffice, for at most this much work.
    pub reduce: Option<u64>,
    pub say: Say,
}

/// Why a claim is open that some process beyond those that the proof looks at may make true.
const UNFOUND: &str = "the proof does not find the member that it asks for";

/// What an attempt says of the goals that fail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Say {
    /// At which step.
    Steps,
    /// Which. The attempt ends at the first claim that fails.
    First,
    /// The same, and at the first given fact that fails too, for facts that are only worth having together.
    Every,
    /// Which.
    Names,
}

/// What an attempt does with integer overflow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflow {
    Wraps,
    Excluded,
}

pub fn run(
    system: &System<'_>,
    terms: Terms,
    goals: &[Goal<'_>],
    overflow: Overflow,
    plan: &Plan,
    refuted: &BTreeMap<usize, Failure>,
    meter: &Meter,
) -> Result<(Outcome, Terms), Halt> {
    let mut search = Search::new(system, terms, goals, meter);
    search.integral = plan.reduce.is_none() || matches!(plan.source, Source::Given(_) | Source::Pointwise(_) | Source::Checked(..));
    search.only = if let Source::Doubted { few, .. } = &plan.source { Some(few.iter().copied().collect()) } else { None };
    search.trims = plan.reduce.is_some() && matches!(plan.source, Source::Given(_));
    let outcome = search.go(overflow, plan, refuted.clone())?;
    Ok((outcome, search.terms))
}

/// What is known of a goal that failed, beyond the step.
pub enum Offers {
    /// A run with these params reaches this state, which contradicts the goal.
    Refuted(String, Vec<(String, u64)>),
    /// Facts that rule a failing step out, as the source writes them. No state of the runs tried
    /// contradicts one, and none is proved.
    Facts(Vec<String>),
}

/// Looks for facts that would help `target` through, which is among the `failed` goals. `given` are
/// known to hold.
pub fn offers(
    system: &System<'_>,
    terms: Terms,
    goals: &[Goal<'_>],
    given: &[Fact],
    failed: &BTreeMap<usize, Failure>,
    target: usize,
    meter: &Meter,
) -> Result<Offers, Halt> {
    let mut search = Search::new(system, terms, goals, meter);
    let mut refuted = BTreeMap::new();
    search.walk(FEW, &mut refuted)?;
    if let Some(Failure { real: true, example: Some(example), values, .. }) = refuted.remove(&target) {
        return Ok(Offers::Refuted(example, values));
    }
    let reached = search.reached.clone();
    let round = failed.get(&target).map_or(0, |f| f.round);
    let proving: Vec<bool> = (0..goals.len()).map(|g| !refuted.contains_key(&g) && failed.get(&g).is_none_or(|f| !f.real && f.round >= round)).collect();
    let mut steps = search.cases(given, Overflow::Excluded, false)?;
    let start = search.start(given, Overflow::Excluded)?;
    search.discharge(&mut steps, &vec![true; given.len()], &proving)?;
    for case in &mut steps {
        let known: Vec<T> = case.before.iter().chain(&case.after).flatten().flatten().copied().collect();
        case.given.extend(known);
        case.given.extend(case.settled.iter().map(|s| s.gives));
    }
    let mut found = Vec::new();
    for short in [true, false] {
        search.terms.short = short;
        search.reached.clone_from(&reached);
        found = directed::Directed::new(&mut search, start.clone(), steps.clone(), proving.clone(), Vec::new())?.offers(target)?;
        if !found.is_empty() {
            break;
        }
    }
    search.terms.short = false;
    found.retain(|wide| !search.excludes_one(&wide[0], &reached));
    let mut out: Vec<String> = Vec::new();
    for wide in &found {
        for some in [&wide[..], &wide[..1]] {
            for general in [true, false] {
                let mut names = Names::new(system);
                names.general = general;
                let texts: Option<Vec<String>> = some.iter().map(|f| written::fact(&search.terms, system, &names, f)).collect();
                let Some(Ok([text])) = texts.map(|t| <[String; 1]>::try_from(saved::merged(t))) else { continue };
                if out.contains(&text) {
                    break;
                }
                if search.outlives(&text, &reached)? {
                    out.push(text);
                    break;
                }
            }
        }
    }
    Ok(Offers::Facts(out))
}

/// A run of one process, too long to walk, that ends in an overflow.
pub fn pumped(system: &System<'_>, terms: Terms, meter: &Meter) -> Result<Option<Gap>, Halt> {
    let mut phase = Phase::new();
    let found = Search::new(system, terms, &[], meter).pumped();
    phase.ends("a loop that overflows");
    found
}

/// One instance of a guess, by the positions at which it speaks.
struct Check {
    guess: usize,
    also: Option<(usize, u64)>,
    holds: T,
}

impl<'s, 'a> Search<'s, 'a> {
    fn new(system: &'s System<'a>, mut terms: Terms, goals: &'s [Goal<'s>], meter: &'s Meter) -> Self {
        let now = view(&terms, &system.state);
        let generic = system.world.mail.any_messages(&system.world, &mut terms);
        let mail = !system.world.mail.families.is_empty();
        let covers = goals
            .iter()
            .map(|g| expression(g.expr, g.line).ok().filter(|_| !g.step && !mail).and_then(|e| Stated::of(&mut terms, system, &now, &e)))
            .collect();
        Search { system, terms, goals, meter, names: Names::new(system), generic, covers, seeks: false, solvers: Mutex::new(Vec::new()), reached: States::default(), unknown: Set::default(), rested: BTreeMap::new(), heard: Vec::new(), leans: None, lessons: Default::default(), trims: false, integral: false, only: None, prints: Default::default(), foretold: Foretold::Nothing, foretold_open: None, mail_wraps: false }
    }

    #[cfg(test)]
    pub(super) fn for_test(system: &'s System<'a>, terms: Terms, meter: &'s Meter) -> Self {
        Search::new(system, terms, &[], meter)
    }
}

/// When the part of an attempt that runs now began, for [`super::solver::tracing`].
struct Phase(Option<std::time::Instant>);

impl Phase {
    fn new() -> Phase {
        Phase(super::solver::tracing().then(std::time::Instant::now))
    }

    fn ends(&mut self, part: &str) {
        let Some(began) = &mut self.0 else { return };
        eprintln!("danger prove: {part}: {:.0} ms", began.elapsed().as_secs_f64() * 1e3);
        *began = std::time::Instant::now();
    }
}

impl Search<'_, '_> {
    fn go(&mut self, overflow: Overflow, plan: &Plan, mut failures: BTreeMap<usize, Failure>) -> Result<Outcome, Halt> {
        let system = self.system;
        let mut phase = Phase::new();
        // How many guesses at the front of the pool are proved by themselves.
        let mut firm = 0;
        let mut saved_pool: Option<usize> = None;
        let pool = match &plan.source {
            Source::Plain | Source::Measured { .. } => {
                let few = matches!(plan.source, Source::Measured { all: false });
                let mut pool = if few { Vec::new() } else { plain::guesses(&mut self.terms, system, false) };
                pool.extend(builtin::exclusion(system));
                self.walk(FEW, &mut failures)?;
                #[cfg(test)]
                if super::is_blind() {
                    failures.clear();
                }
                if let Source::Measured { all } = plan.source {
                    self.explore(1500, &mut failures)?;
                    pool.extend(self.measured(all)?);
                } else if self.goals.iter().any(|g| g.expr.iter().any(|t| t.is("wrapping_sub"))) {
                    // Try observed separation before falling back to fixed counts.
                    pool.extend(self.spacing(&self.numbers())?);
                }
                self.unrefuted(&mut pool)?;
                pool
            }
            Source::Outline { .. } | Source::Doubted { looks: true, .. } => {
                let mut pool = plain::guesses(&mut self.terms, system, true);
                pool.retain(|f| messages::obvious(system, &self.terms, f));
                self.walk(FEW, &mut failures)?;
                #[cfg(test)]
                if super::is_blind() {
                    failures.clear();
                }
                self.unrefuted(&mut pool)?;
                if let Source::Doubted { facts: more, .. } = &plan.source {
                    pool.extend(more.iter().filter(|f| builtin::fits(system, f)).cloned());
                }
                pool
            }
            Source::Doubted { facts, looks: false, .. } => facts.iter().filter(|f| builtin::fits(system, f)).cloned().collect(),
            Source::Given(facts) | Source::Checked(facts, ..) => {
                // A run that gets to code that the prover cannot read shows that no search helps.
                let mut sites = system.stops.iter().flat_map(|s| &s.sites);
                if matches!(plan.source, Source::Checked(..)) && sites.any(|s| s.kind == super::eval::Kind::Unread) {
                    self.walk(FEW, &mut BTreeMap::new())?;
                }
                let mut pool: Vec<Fact> = facts.iter().filter(|f| builtin::fits(system, f)).cloned().collect();
                saved_pool = Some(pool.len());
                let want_olds = matches!(&plan.source, Source::Checked(_, _, asked) if asked.contains(&builtin::Id::Panic))
                    || (matches!(&plan.source, Source::Given(_)) && system.ensured_olds.iter().any(|m| !m.is_empty()));
                if want_olds {
                    pool.extend(builtin::old_clauses(&self.terms, system));
                }
                pool
            }
            Source::Pointwise(facts) => {
                let mut pool: Vec<Fact> = facts.iter().filter(|f| builtin::fits(system, f)).cloned().collect();
                saved_pool = Some(pool.len());
                // An attempt from given facts has a pool small enough to settle. What the claims
                // need beyond the given facts — the place a record is made in, or what one element
                // of an array holds — the plain pool knows, at a size the steps cannot pay for.
                // The pointwise guesses say just those, and small runs refute most of them.
                let mut more = plain::pointwise(&mut self.terms, system, self.goals);
                if !more.is_empty() {
                    self.walk(FEW, &mut failures)?;
                    #[cfg(test)]
                    if super::is_blind() {
                        failures.clear();
                    }
                    self.unrefuted(&mut more)?;
                    pool.append(&mut more);
                }
                pool
            }
            Source::Timed(facts) => {
                let mut pool = plain::guesses(&mut self.terms, system, true);
                pool.extend(builtin::exclusion(system));
                self.walk(FEW, &mut failures)?;
                #[cfg(test)]
                if super::is_blind() {
                    failures.clear();
                }
                if failures.keys().any(|g| !self.goals[*g].helper) {
                    return Ok(Outcome { failures, helpers: Vec::new(), open: BTreeSet::new(), facts: None, builtins: Vec::new() });
                }
                pool.extend(self.timed(system.limit)?);
                self.unrefuted(&mut pool)?;
                pool.extend(facts.iter().filter(|f| builtin::fits(system, f)).cloned());
                pool
            }
            Source::Sifted => {
                let mut pool = self.spoken(true);
                self.walk(FEW, &mut failures)?;
                pool.retain(|g| builtin::telling(system, g, overflow));
                self.unrefuted(&mut pool)?;
                self.sift(&mut pool, overflow, 0)?;
                return Ok(Outcome { failures, helpers: pool, open: BTreeSet::new(), facts: None, builtins: Vec::new() });
            }
            Source::Witnessed(facts, ..) | Source::Eventual { facts, lean: false } => {
                let (most, sifted) = match &plan.source {
                    Source::Witnessed(_, most, sifted) => (*most, sifted.as_ref()),
                    _ => (None, None),
                };
                let mail = !system.world.mail.families.is_empty();
                let mut pool = self.spoken(mail);
                let mut more = builtin::exclusion(system);
                more.extend(builtin::indexed(&self.terms, system));
                more.extend(builtin::witnessed(&mut self.terms, system));
                more.extend(builtin::answered(system));
                if matches!(plan.source, Source::Eventual { .. }) {
                    more.extend(builtin::queued(system));
                    more.extend(builtin::due(&self.terms, system));
                }
                self.walk(FEW, &mut failures)?;
                for some in [&mut pool, &mut more] {
                    some.retain(|g| builtin::telling(system, g, overflow));
                }
                self.unrefuted(&mut more)?;
                // No run refutes what is proved.
                let known: BTreeSet<&Fact> = sifted.into_iter().flatten().collect();
                let (mut sure, mut rest): (Vec<Fact>, Vec<Fact>) = pool.into_iter().partition(|g| known.contains(g));
                // The same attempt would refute the others again.
                if sifted.is_none() || overflow == Overflow::Excluded || most.is_some() {
                    let settled = sure.len();
                    self.unrefuted(&mut rest)?;
                    sure.append(&mut rest);
                    if mail {
                        self.sift(&mut sure, overflow, settled)?;
                    }
                }
                pool = sure;
                if mail {
                    firm = pool.len();
                }
                pool.extend(more);
                pool.extend(facts.iter().filter(|f| builtin::fits(system, f)).cloned());
                pool
            }
            Source::Demanded(ids, known) => {
                self.walk(MANY, &mut failures)?;
                let demands = self.demands(ids, overflow, known)?;
                let helpers = if demands.is_empty() { Vec::new() } else { self.directed(overflow, &failures, demands, known)? };
                let all: Option<Vec<String>> = helpers.iter().map(|f| written::fact(&self.terms, system, &self.names, f)).collect();
                let facts = all.map(|all| Written { all, ..Written::default() });
                return Ok(Outcome { failures, helpers, open: BTreeSet::new(), facts, builtins: Vec::new() });
            }
            Source::Eventual { facts, lean: true } => {
                let mail = !system.world.mail.families.is_empty();
                let mut pool = builtin::due(&self.terms, system);
                pool.extend(builtin::local_bools(&self.terms, system));
                if mail {
                    pool.extend(builtin::branch_entry(&mut self.terms, system));
                } else {
                    pool.extend(builtin::indexed(&self.terms, system));
                    pool.extend(builtin::witnessed_liveness(&mut self.terms, system, self.goals.iter().any(|g| g.lemma)));
                }
                self.walk(FEW, &mut failures)?;
                pool.retain(|g| builtin::telling(system, g, overflow));
                self.unrefuted(&mut pool)?;
                pool.extend(facts.iter().filter(|f| builtin::fits(system, f)).cloned());
                pool
            }
            Source::Search => {
                self.walk(MANY, &mut failures)?;
                #[cfg(test)]
                if super::is_blind() {
                    failures.clear();
                }
                if (0..self.goals.len()).any(|g| !self.goals[g].helper && !failures.contains_key(&g)) { self.directed(overflow, &failures, Vec::new(), &[])? } else { Vec::new() }
            }
        };
        let alone = matches!(plan.source, Source::Outline { helped: false } | Source::Doubted { .. });
        let saved_pool = saved_pool.unwrap_or(pool.len());
        phase.ends("guesses");
        let mut cases = self.cases(&pool, overflow, alone)?;
        let mut start = self.start(&pool, overflow)?;
        let mut alive: Vec<bool> = vec![true; pool.len()];
        let covers = if system.world.mail.families.is_empty() { Vec::new() } else { messages::covers(&pool) };
        let mut proving: Vec<bool> = (0..self.goals.len()).map(|g| !failures.contains_key(&g)).collect();
        self.possible(&start)?;
        phase.ends("building the steps");
        // Whether to ask about the built-in claims, and about a deadlock among them.
        let builtins = match &plan.source {
            Source::Witnessed(..) => Some(true),
            Source::Checked(_, _, about) => Some(about.contains(&Id::Deadlock)),
            _ => None,
        };
        let mut round = 0;
        if !alone && !system.world.mail.families.is_empty() {
            self.asides(&mut cases, &pool, overflow)?;
        }
        if alone && !matches!(plan.source, Source::Doubted { looks: false, .. }) {
            self.settle(&start, &mut cases, &mut alive, &covers, &vec![false; self.goals.len()], firm, 0, false)?;
        }
        // The pointwise pool is large enough that settling it can take the attempt's whole share.
        // Its questions never bit-blast, and the settle keeps a fourth of what is left for the claims.
        let shallow = matches!(plan.source, Source::Pointwise(..));
        loop {
            if !alone {
                let floor = if shallow { self.meter.left() / 4 } else { 0 };
                self.settle(&start, &mut cases, &mut alive, &covers, &proving, firm, floor, shallow)?;
            }
            phase.ends("settling the guesses");
            let alive = standing(&alive, &covers);
            if alone {
                self.discharge(&mut cases, &alive, &proving)?;
            }
            if round == 0 && !system.world.mail.families.is_empty() {
                let asked: Vec<bool> = self.goals.iter().enumerate().map(|(g, goal)| proving[g] && !self.is_apart(g) && (!goal.given || plan.reduce.is_some())).collect();
                self.focus(&mut cases, &pool, &alive, &asked, overflow)?;
            }
            phase.ends("focusing");
            let has_open = proving.iter().zip(self.goals).any(|(p, g)| *p && !g.given);
            self.foretold = match builtins {
                _ if plan.reduce.is_some() || trail::known() == 0 || !has_open => Foretold::Nothing,
                Some(deadlock) => Foretold::Builtins { deadlock },
                None => Foretold::Lines,
            };
            let names = std::mem::take(&mut self.names);
            let said = (plan.say != Say::Names).then_some((&names, plan.say));
            let broken = if plan.reduce.is_some() && has_open && super::solver::Tiring::is_kept_for_later() {
                // What the attempt asks once all claims hold, which most often do where facts are to be saved.
                self.terms.settle();
                let (meter, unwanted) = self.meter.ahead();
                let mut own = self.apart(&meter);
                own.generic.clone_from(&self.generic);
                own.names = names.clone();
                own.leans = system.partial().then(Leans::default);
                let (first, before) = (start.clone(), cases.clone());
                let (broken, ()) = super::both(
                    || {
                        let broken = self.broken(&start, &mut cases, (&pool, &alive, &proving), overflow, said);
                        if !broken.as_ref().is_ok_and(Vec::is_empty) {
                            unwanted.raise();
                        }
                        broken
                    },
                    || match builtins {
                        Some(deadlock) => drop(own.builtins(&first, &before, &pool, &alive, &proving, overflow, deadlock)),
                        None => drop(own.open(&first, &before, &alive, &proving)),
                    },
                );
                broken
            } else {
                self.broken(&start, &mut cases, (&pool, &alive, &proving), overflow, said)
            };
            self.names = names;
            phase.ends("checking the claims");
            let broken = broken?;
            if broken.is_empty() {
                if self.only.is_some() {
                    return Err(Halt::Failed("none of a few claims fails".into()));
                }
                break;
            }
            if plan.say == Say::Every {
                // The rest was not asked, so nothing counts as proved.
                return Err(Halt::Failed("the given facts do not all hold".into()));
            }
            for (g, failure) in broken {
                proving[g] = false;
                failures.insert(g, Failure { round, ..failure });
            }
            if plan.say == Say::First && failures.keys().any(|g| !self.goals[*g].helper) {
                // Whoever doubts a claim asks again beside these.
                let helpers = if self.only.is_some() { pool.into_iter().zip(alive).filter(|(_, alive)| *alive).map(|(fact, _)| fact).collect() } else { Vec::new() };
                return Ok(Outcome { failures, helpers, open: BTreeSet::new(), facts: None, builtins: Vec::new() });
            }
            round += 1;
        }
        let alive = standing(&alive, &covers);
        if matches!(plan.source, Source::Timed(_)) && !failures.keys().any(|g| !self.goals[*g].helper) && !self.moves(&builtin::Known { pool: &pool, alive: &alive, proving: &proving })? {
            let last = self.goals.len() - 1;
            let reason = "nothing shows that some process can step before the answer".to_owned();
            failures.insert(last, Failure { round, real: false, reached: false, reason, example: None, values: Vec::new(), movers: Vec::new(), stuck: None, cause: None, contradicted_lemmas: Vec::new() });
        }
        if matches!(plan.source, Source::Eventual { .. }) && !failures.keys().any(|g| !self.goals[*g].helper) {
            if let Some(reason) = self.eventually(&builtin::Known { pool: &pool, alive: &alive, proving: &proving }, overflow)? {
                let last = self.goals.iter().rposition(|g| !g.helper).unwrap_or(0);
                failures.insert(last, Failure { round, real: false, reached: false, reason, example: None, values: Vec::new(), movers: Vec::new(), stuck: None, cause: None, contradicted_lemmas: Vec::new() });
            }
        }
        self.leans = plan.reduce.filter(|_| system.partial()).map(|_| Leans::default());
        let builtins = match builtins {
            Some(deadlock) => self.builtins(&start, &cases, &pool, &alive, &proving, overflow, deadlock)?,
            None => Vec::new(),
        };
        let any_proved = proving.iter().zip(self.goals).any(|(p, g)| *p && !g.given);
        let open = if builtins.is_empty() {
            if any_proved { self.open(&start, &cases, &alive, &proving)? } else { BTreeSet::new() }
        } else {
            builtins.iter().flat_map(|b| b.gaps.iter().filter_map(|g| Some((g.line?, g.kind?)))).collect()
        };
        phase.ends("overflow and panic");
        let complete = failures.keys().all(|g| self.goals[*g].helper);
        let facts = if let (Some(most), true) = (plan.reduce, complete) {
            if saved_pool > 0 && saved_pool < pool.len() {
                for case in std::iter::once(&mut start).chain(cases.iter_mut()) {
                    for (k, before) in case.before.iter().enumerate().skip(saved_pool) {
                        if alive[k] {
                            case.given.extend(before.iter().flatten().copied());
                        }
                    }
                }
            }
            let names = std::mem::take(&mut self.names);
            let leaned = self.leans.take().filter(|_| !builtins.is_empty()).map(|l| l.on);
            let meter = self.meter.apart(most);
            let kept = Kept { start: &start, cases: &cases, pool: &pool[..saved_pool], alive: &alive[..saved_pool], proving: &proving, open: &open, leaned: leaned.as_ref(), meter: &meter };
            let facts = reduce::facts(self, &names, &kept);
            self.names = names;
            self.meter.absorb(&meter);
            Some(facts?)
        } else {
            None
        };
        phase.ends("what to save");
        let helpers = pool.into_iter().take(saved_pool).zip(alive).filter(|(_, alive)| *alive).map(|(fact, _)| fact).collect();
        Ok(Outcome { failures, helpers, open, facts, builtins })
    }

    /// The plain guesses, or the more likely ones where a program with mailboxes has too many.
    fn spoken(&mut self, mail: bool) -> Vec<Fact> {
        let mut pool = plain::guesses(&mut self.terms, self.system, mail);
        if mail && pool.len() > EVERY {
            pool.retain(|g| messages::obvious(self.system, &self.terms, g));
        }
        pool
    }

    /// Keeps the guesses that hold with no claim's help, as the first `firm` are known to.
    fn sift(&mut self, pool: &mut Vec<Fact>, overflow: Overflow, firm: usize) -> Result<(), Halt> {
        let (mut cases, start) = (self.cases(pool, overflow, true)?, self.start(pool, overflow)?);
        let covers = messages::covers(pool);
        let mut alive = vec![true; pool.len()];
        self.settle(&start, &mut cases, &mut alive, &covers, &vec![false; self.goals.len()], firm, 0, false)?;
        let mut alive = alive.into_iter();
        pool.retain(|_| alive.next() == Some(true));
        Ok(())
    }

    /// Whether `fact` rules out a single value of a word that counts. The next value would only ask for
    /// the next such fact.
    fn excludes_one(&self, fact: &Fact, reached: &States) -> bool {
        let now = view(&self.terms, &self.system.state);
        let counts = |w: &Word| {
            let leaf = match w {
                Word::Global(name) => now.globals.get(name),
                Word::Local(role, name) => choices(self.system, &fact.who).first().and_then(|picked| now.slots[picked[*role]].locals.get(name)),
                Word::Param(_) | Word::Cell(_) | Word::Number(_) => return false,
                _ => return true,
            };
            let values: BTreeSet<u64> = leaf.iter().flat_map(|l| reached.iter().filter_map(|state| state.get(l.0).map(|v| v.word()))).collect();
            values.len() > KINDS
        };
        fact.any.iter().any(|atom| match atom {
            Atom::Compare(Order::Ne, w, Word::Number(_)) | Atom::Compare(Order::Ne, Word::Number(_), w) => counts(w),
            _ => false,
        })
    }

    /// Whether the fact that `text` writes has a meaning and is true in every state of `reached`.
    fn outlives(&mut self, text: &str, reached: &States) -> Result<bool, Halt> {
        let Ok(fact) = saved::Fact::parse(text) else { return Ok(false) };
        let goal = Goal { name: text, line: 1, expr: &fact.expr, step: false, lemma: false, helper: true, given: false, by: None, pre_all: false };
        let system = self.system;
        let Ok(says) = claim(system, &mut self.terms, (&system.state, None), &goal, Reading::Seen, Overflow::Wraps, (&Keys::new(), &[])) else { return Ok(false) };
        if says.partial {
            return Ok(false);
        }
        let mut all = vec![says.holds];
        for site in &says.overflows {
            all.push(self.terms.not(site.when));
        }
        let holds = self.terms.and(&all);
        let mut memo = Memo::new(self.terms.len());
        for state in reached.iter() {
            state.show(&mut memo);
            if self.terms.word(holds, &mut memo, &mut Value::zero) == 0 {
                return Ok(false);
            }
            self.meter.charge(memo.work())?;
        }
        Ok(true)
    }

    fn directed(&mut self, overflow: Overflow, failures: &BTreeMap<usize, Failure>, demands: Vec<Demand>, given: &[Fact]) -> Result<Vec<Fact>, Halt> {
        let (mut start, mut steps) = (self.start(given, overflow)?, self.cases(given, overflow, false)?);
        let proving: Vec<bool> = (0..self.goals.len()).map(|g| !failures.contains_key(&g)).collect();
        let alive = vec![true; given.len()];
        self.discharge(&mut steps, &alive, &proving)?;
        for case in std::iter::once(&mut start).chain(&mut steps) {
            let known: Vec<T> = case.before.iter().chain(&case.after).flatten().flatten().copied().collect();
            case.given.extend(known);
            case.given.extend(&case.network);
            case.given.extend(case.settled.iter().map(|s| s.gives));
        }
        self.terms.short = true;
        let found = directed::Directed::new(self, start, steps, proving, demands).and_then(directed::Directed::facts);
        self.terms.short = false;
        found
    }

    /// An empty set of instances would make every claim hold.
    fn possible(&self, start: &Case) -> Result<(), Halt> {
        let mut z3 = self.solver()?;
        z3.reset()?;
        self.assume(&mut z3, &start.given, &mut Set::default())?;
        let verdict = z3.check(self.meter)?;
        self.solvers.lock().unwrap().push(z3);
        if verdict == Verdict::Unsat { Err(Halt::Failed("no parameters satisfy the model's constraints".into())) } else { Ok(()) }
    }

    /// Cells about which nothing is known: a fact proved at them holds at every cell.
    fn cells(&mut self) -> Vec<T> {
        (0..QUANTIFIED).map(|k| self.terms.fresh(&format!("cell{k}"), Sort::Scalar(Scalar::Bv(64)))).collect()
    }

    /// The steps, with what is known before each. If the guesses are to stand `alone`, that leaves
    /// out the claims.
    fn cases(&mut self, pool: &[Fact], overflow: Overflow, alone: bool) -> Result<Vec<Case>, Halt> {
        let system = self.system;
        let mail = !system.world.mail.families.is_empty();
        // The leaf terms of `system.state` that each non-step goal reads: a step that writes none
        // of them preserves the goal identically.
        let generic = self.generic.clone();
        let mut goal_reads: Vec<GoalReads> = Vec::with_capacity(self.goals.len());
        let mut skip_given: Vec<bool> = vec![false; self.goals.len()];
        for (g, goal) in self.goals.iter().enumerate() {
            if !mail || goal.step || self.covers[g].is_some() {
                goal_reads.push(None);
                continue;
            }
            match claim(system, &mut self.terms, (&system.state, None), goal, Reading::Claim(Vec::new()), overflow, (&generic, &[])) {
                Ok(c) => {
                    if goal.given && overflow == Overflow::Wraps && c.spared.is_empty() {
                        skip_given[g] = true;
                    }
                    if !c.partial && !c.sought && self.terms.as_bool(c.holds).is_none() {
                        let mut reads: Set = self.terms.free(c.holds).into_iter().collect();
                        for s in c.overflows.iter().chain(&c.panics).chain(&c.spared) {
                            reads.extend(self.terms.free(s.when));
                        }
                        goal_reads.push(Some((reads, c.overflows)));
                    } else {
                        goal_reads.push(None);
                    }
                }
                Err(_) => goal_reads.push(None),
            }
        }
        let pool_families: BTreeSet<usize> = pool.iter().filter_map(|p| Some(p.said.as_ref()?.family)).collect();
        let groups = system.world.mail.groups(&system.state);
        let ctx = CaseCtx { pool, pool_families: &pool_families, goal_reads: &goal_reads, skip_given: &skip_given, groups: &groups };
        let one = |own: &mut Search<'_, '_>, step: &Transition| own.case(step, &ctx, overflow, alone);
        if mail {
            return self.each_step(|own, place| one(own, &system.transitions[place]));
        }
        let mut out = Vec::with_capacity(system.transitions.len());
        for step in &system.transitions {
            let built = self.terms.len();
            out.push(one(self, step)?);
            self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
        }
        Ok(out)
    }

    /// One step, with what is known before it.
    fn case(&mut self, step: &Transition, ctx: &CaseCtx<'_>, overflow: Overflow, alone: bool) -> Result<Case, Halt> {
        let CaseCtx { pool, pool_families, goal_reads, skip_given, groups } = *ctx;
        let system = self.system;
        let mail = !system.world.mail.families.is_empty();
        let mut pre = system.state.clone();
        pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
        let mut given = step.when.clone();
        given.extend(&system.shape);
        given.extend(&step.tallied.bounds);
        let mut sides = step.tallied.sides.clone();
        sides.extend(system.witnesses.related(&system.world, &mut self.terms, &pre));
        sides.retain(|group| group.iter().all(|s| self.terms.as_bool(s.gives) != Some(true)));
        sides.sort_unstable();
        sides.dedup();
        for site in &step.sites {
            if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                given.push(self.terms.not(site.when));
            }
        }
        let mut keys = Keys::new();
        for &f in pool_families {
            if let Some(g) = self.generic.get(&group(f)) {
                keys.insert(group(f), g.clone());
            }
        }
        for choice in step.arrival.iter().flat_map(|a| &a.choices) {
            keys.entry(group(choice.family)).or_default().push(choice.key.clone());
        }
        let kept = self.working_on(&pre, step.slot, &mut keys)?;
        named(&self.terms, groups, &given, &mut keys);
        let own = given.len();
        let (before, after) = (watched(&mut self.terms, system, &pre), watched(&mut self.terms, system, &step.next));
        let fresh = self.cells();
        let implied = self.implied((&after, &step.next), fresh[0]);
        let writes = step_writes(&self.terms, &system.state, &step.next);
        let mut stated = Vec::with_capacity(self.goals.len());
        for (g, goal) in self.goals.iter().enumerate() {
            if skip_given[g] {
                stated.push(Claim {
                    holds: self.terms.bool(true),
                    overflows: Vec::new(),
                    spared: Vec::new(),
                    panics: Vec::new(),
                    skolems: Vec::new(),
                    sought: false,
                    tried: Vec::new(),
                    unshown: false,
                    unsettled: false,
                    partial: false,
                    read: Vec::new(),
                    used_cells: false,
                });
                continue;
            }
            if let (Some(w), Some((r, base_over))) = (&writes, &goal_reads[g]) {
                if r.is_disjoint(w) {
                    if overflow == Overflow::Excluded && !goal.helper && !base_over.is_empty() && quantifiers(system, goal) == 0 {
                        let over: Vec<T> = base_over.iter().map(|s| s.when).collect();
                        let over = self.terms.or(&over);
                        let fine = self.terms.not(over);
                        given.push(fine);
                    }
                    stated.push(Claim {
                        holds: self.terms.bool(true),
                        overflows: Vec::new(),
                        spared: Vec::new(),
                        panics: Vec::new(),
                        skolems: Vec::new(),
                        sought: false,
                        tried: Vec::new(),
                        unshown: false,
                        unsettled: false,
                        partial: false,
                        read: Vec::new(),
                        used_cells: false,
                    });
                    continue;
                }
            }
            let old = (!goal.helper).then_some(&pre);
            let mut c = self.stated_by(&step.next, old, goal, Reading::Claim(Vec::new()), overflow, (&keys, &[]))?;
            if let Some(kept) = self.covers[g].as_ref().and_then(|c| c.kept(&mut self.terms, system, (&before, &pre), (&after, &step.next), fresh[0])) {
                let any: Vec<T> = [kept].into_iter().chain(implied[g].as_ref().map(|i| i.flag)).chain(c.spared.iter().map(|s| s.when)).collect();
                c.holds = self.terms.or(&any);
            }
            stated.push(c);
        }
        let mut roots: Vec<T> = if mail { step.when.clone() } else { stated.iter().map(|c| c.holds).collect() };
        if !mail {
            roots.extend(stated.iter().flat_map(|c| &c.skolems));
            roots.extend(&given);
        }
        if mail {
            roots.extend(sides.iter().flatten().map(|s| s.unless));
        }
        named(&self.terms, groups, &roots, &mut keys);
        for v in after.arrays.values() {
            roots.extend(words(v));
        }
        if !mail {
            roots.push(after.slots[step.slot].pc);
            roots.extend(after.slots[step.slot].locals.values().map(|l| l.0));
        }
        let sought = stated.iter().any(|c| c.sought);
        let mut held = Vec::new();
        if sought {
            held.extend(before.slots[step.slot].locals.values().filter(|(_, shape)| *shape == super::cover::LONG).map(|l| l.0));
        }
        let mut at = self.places(&roots, &held);
        at.extend(&fresh);
        let all_skip = (0..self.goals.len()).all(|g| skip_given[g]) && sides.is_empty() && !pool.iter().any(|f| f.said.is_some());
        let (pool_unchanged, cached_after) = if all_skip {
            let terms = &mut self.terms;
            let generic = &self.generic;
            let mut post_all = Vec::with_capacity(pool.len());
            let mut unchanged = true;
            for f in pool {
                let pre_t = instances(terms, system, (&before, &pre), f, &at, &keys);
                let post_t = shown(terms, system, Some(&before), (&after, &step.next), f, &fresh, generic);
                if unchanged
                    && !post_t.as_ref().is_some_and(|post| {
                        post.iter().all(|t| terms.as_bool(*t) == Some(true) || pre_t.as_ref().is_some_and(|b| b.contains(t)))
                    })
                {
                    unchanged = false;
                }
                post_all.push(post_t);
            }
            (unchanged, Some(post_all))
        } else {
            (false, None)
        };
        let Assumed { known, members, mut network, spilled: presumable } = if alone || pool_unchanged {
            let mut net_roots = roots.clone();
            net_roots.extend(&given);
            let asked: Vec<T> = sides.iter().flatten().map(|s| s.unless).collect();
            let met = if mail && !asked.is_empty() {
                let read = self.terms.keys(&asked);
                system.world.mail.witnesses_from(&system.world, &mut self.terms, &pre, read.iter().map(|(m, k)| (*m, k.as_slice())), &mut keys, &mut BTreeSet::new())
            } else {
                Vec::new()
            };
            let mut network = self.network(&pre, &keys, &net_roots)?;
            network.extend(met);
            Assumed { known: vec![None; self.goals.len()], members: Vec::new(), network, spilled: Vec::new() }
        } else {
            self.assumed_in(&pre, groups, &before, &roots, &mut keys, &at, overflow, Among::All)?
        };
        network.extend(kept);
        if sought {
            self.seeks = true;
            let mut among: Vec<T> = self.terms.indexes(&known.iter().flatten().copied().collect::<Vec<T>>());
            among.extend(&at);
            among.extend(members);
            among.sort_unstable();
            among.dedup();
            for (c, goal) in stated.iter_mut().zip(self.goals).filter(|(c, _)| c.sought) {
                let old = (!goal.helper).then_some(&pre);
                *c = self.stated_by(&step.next, old, goal, Reading::Claim(among.clone()), overflow, (&keys, &c.skolems))?;
            }
        }
        let (mut claims, mut spilled, mut chosen, mut risky) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (g, (c, goal)) in stated.into_iter().zip(self.goals).enumerate() {
            chosen.push(Chosen { skolems: c.skolems.clone(), partial: c.partial, sought: c.sought });
            if goal.step {
                risky.extend(c.overflows.iter().chain(&c.panics).map(|s| (g, s.clone())));
            }
            claims.push(Some(self.exact(c, overflow, goal, &mut given, &mut spilled)));
        }
        let mut presumed = Vec::new();
        if overflow == Overflow::Excluded {
            given.extend(presumable.iter().filter(|(g, s)| s.reached == Reached::Always && (mail || quantifiers(system, &self.goals[*g]) == 0)).map(|(_, s)| self.terms.not(s.when)));
            presumed.extend(presumable.into_iter().filter(|(g, _)| chosen[*g].partial).map(|(_, s)| s));
        }
        let (counts, tallies) = self.counted(pool, (&after, &step.next), &implied);
        let terms = &mut self.terms;
        let generic = &self.generic;
        let post = cached_after.unwrap_or_else(|| {
            pool.iter().map(|g| shown(terms, system, Some(&before), (&after, &step.next), g, &fresh, generic)).collect()
        });
        Ok(Case {
            own,
            given,
            before: pool.iter().map(|g| instances(terms, system, (&before, &pre), g, &at, &keys)).collect(),
            after: post,
            counts,
            tallies,
            implied,
            focus: Vec::new(),
            chosen,
            claims,
            known,
            network,
            keys,
            spilled,
            presumed,
            at,
            risky,
            sides,
            denied: BTreeSet::new(),
            settled: Vec::new(),
            aside: None,
        })
    }

    fn implied(&mut self, after: (&View, &State), at: T) -> Vec<Option<Implied>> {
        let (terms, system) = (&mut self.terms, self.system);
        self.covers.iter().map(|c| c.as_ref().map(|c| c.implied(terms, system, after, at))).collect()
    }

    /// What `cover` says after a step once it is shown: its count, and each goal that follows.
    fn count(&mut self, cover: &Cover, after: &View, implied: &[Option<Implied>]) -> Option<T> {
        let mut all = vec![cover.bound(&mut self.terms, self.system, after)?];
        let (terms, system) = (&mut self.terms, self.system);
        all.extend(self.covers.iter().zip(implied).filter_map(|(c, i)| c.as_ref()?.told(terms, system, after, i.as_ref()?, cover)));
        Some(self.terms.and(&all))
    }

    fn counted(&mut self, pool: &[Fact], after: (&View, &State), implied: &[Option<Implied>]) -> (Vec<Option<T>>, Vec<Option<T>>) {
        let counts = pool.iter().map(|f| Cover::of(f).and_then(|c| self.count(c, after.0, implied))).collect();
        let (terms, system) = (&mut self.terms, self.system);
        (counts, self.covers.iter().map(|c| c.as_ref().and_then(|c| c.bound(terms, system, after))).collect())
    }

    /// The array cells and processes that `roots` and `skolems` read.
    fn places(&self, roots: &[T], skolems: &[T]) -> Vec<T> {
        let mut at: Vec<T> = self.terms.indexes(roots).into_iter().filter(|t| self.terms.width(*t) == 64).collect();
        at.extend(self.system.state.slots.iter().map(|s| s.index));
        at.extend(skolems.iter().filter(|t| self.terms.sort(**t) == Sort::Scalar(Scalar::Bv(64))));
        at.sort_unstable();
        at.dedup();
        at.truncate(40);
        at
    }

    /// What goal `g` says as a hypothesis of `state`.
    fn heard_slot(&mut self, state: &State, overflow: Overflow) -> usize {
        if let Some(place) = self.heard.iter().rposition(|h| h.overflow == overflow && h.state == *state) {
            return place;
        }
        if self.heard.len() == HEARD {
            self.heard.remove(0);
        }
        self.heard.push(Heard {
            state: state.clone(),
            overflow,
            goals: vec![Vec::new(); self.goals.len()],
            consistent: HashMap::new(),
            balanced: HashMap::new(),
            genuine: HashMap::new(),
        });
        self.heard.len() - 1
    }

    fn heard_in(&mut self, place: usize, state: &State, g: usize, at: &[T], keys: &Keys, overflow: Overflow) -> Parsed<&Claim> {
        if let Some(idx) = self.heard[place].goals[g].iter().position(|(cells, c)| (!c.used_cells || cells == at) && c.at(keys)) {
            return Ok(&self.heard[place].goals[g][idx].1);
        }
        let c = claim(self.system, &mut self.terms, (state, None), &self.goals[g], Reading::Assume(at.to_vec()), overflow, (keys, &[]))?;
        let bucket = &mut self.heard[place].goals[g];
        bucket.push((at.to_vec(), c));
        Ok(&bucket.last().expect("just pushed").1)
    }

    /// The claims and the network at `pre`, read at the messages in `keys` and at those that they
    /// name in turn.
    fn assumed(&mut self, pre: &State, roots: &[T], keys: &mut Keys, at: &[T], overflow: Overflow) -> Result<Assumed, Halt> {
        self.assumed_up_to(pre, roots, keys, at, overflow, Among::All)
    }

    /// Like [`Search::assumed`], optionally skipping `lemma`s after `upto` so earlier lemmas do
    /// not pay for or instantiate witnesses from later ones.
    fn assumed_up_to(&mut self, pre: &State, roots: &[T], keys: &mut Keys, at: &[T], overflow: Overflow, among: Among) -> Result<Assumed, Halt> {
        let system = self.system;
        let groups = system.world.mail.groups(&system.state);
        let now = watched(&mut self.terms, system, pre);
        self.assumed_in(pre, &groups, &now, roots, keys, at, overflow, among)
    }

    #[allow(clippy::too_many_arguments)]
    fn assumed_in(
        &mut self,
        pre: &State,
        groups: &BTreeMap<T, String>,
        now: &View,
        roots: &[T],
        keys: &mut Keys,
        at: &[T],
        overflow: Overflow,
        among: Among,
    ) -> Result<Assumed, Halt> {
        let system = self.system;
        let counts: Vec<Option<T>> = self.covers.iter().map(|c| c.as_ref().and_then(|c| c.bound(&mut self.terms, system, (now, pre)))).collect();
        self.assumed_with(pre, groups, &counts, roots, keys, at, overflow, among)
    }

    #[allow(clippy::too_many_arguments)]
    fn assumed_with(
        &mut self,
        pre: &State,
        groups: &BTreeMap<T, String>,
        counts: &[Option<T>],
        roots: &[T],
        keys: &mut Keys,
        at: &[T],
        overflow: Overflow,
        among: Among,
    ) -> Result<Assumed, Halt> {
        let system = self.system;
        let mut known: Vec<Option<T>> = Vec::new();
        let (mut told, mut witnessed) = (BTreeSet::new(), Vec::new());
        let (mut spilled, mut members) = (Vec::new(), Vec::new());
        let mut seen_bits = Vec::new();
        let mut found_keys = Vec::new();
        let mut root_keys = Vec::new();
        let mut read = Vec::new();
        self.terms.keys_into(roots, &mut Vec::new(), &mut root_keys);
        let place = self.heard_slot(pre, overflow);
        for _ in 0..NAMED {
            known.clear();
            members.clear();
            spilled.clear();
            for (g, goal) in self.goals.iter().enumerate() {
                known.push(if goal.step || !among.has(self.goals, g) {
                    None
                } else {
                    match self.heard_in(place, pre, g, at, keys, overflow) {
                        Ok(c) => {
                            members.extend(c.skolems.iter().take(WITNESSES).copied());
                            let mut holds = vec![c.holds];
                            holds.extend(counts[g]);
                            let mut to_not = Vec::new();
                            for site in c.overflows.iter().filter(|s| !goal.helper && s.reached != Reached::Maybe) {
                                if overflow == Overflow::Excluded && site.reached == Reached::IfTrue {
                                    to_not.push(site.when);
                                }
                                spilled.push((g, site.clone()));
                            }
                            for when in to_not {
                                holds.push(self.terms.not(when));
                            }
                            Some(self.terms.and(&holds))
                        }
                        Err(_) if goal.helper => None,
                        Err(refusal) => return Err(refusal.into()),
                    }
                });
            }
            read.clear();
            read.extend(known.iter().flatten().copied());
            self.terms.keys_into(&read, &mut seen_bits, &mut found_keys);
            let named = named_from(found_keys.iter().map(|(_, m, k)| (*m, k.as_slice())), groups, keys);
            let merged = merge_sorted_keys(&found_keys, &root_keys);
            let found = system.world.mail.witnesses_from(
                &system.world,
                &mut self.terms,
                pre,
                merged.iter().copied(),
                keys,
                &mut told,
            );
            let grew = named || !found.is_empty();
            witnessed.extend(found);
            if !grew {
                break;
            }
        }
        let mut net_roots: Vec<T> = roots.to_vec();
        net_roots.extend(known.iter().flatten().copied());
        let mut network = self.network_in(place, pre, keys, &net_roots)?;
        network.extend(witnessed);
        Ok(Assumed { known, members, network, spilled })
    }

    fn focus_step<'a>(&mut self, step: &Transition, groups: &'a BTreeMap<T, String>) -> Result<FocusStep<'a>, Halt> {
        let system = self.system;
        let mut pre = system.state.clone();
        pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
        let (before, after) = (watched(&mut self.terms, system, &pre), watched(&mut self.terms, system, &step.next));
        let counts: Vec<Option<T>> = self.covers.iter().map(|c| c.as_ref().and_then(|c| c.bound(&mut self.terms, system, (&before, &pre)))).collect();
        let mut base_keys = Keys::new();
        for choice in step.arrival.iter().flat_map(|a| &a.choices) {
            base_keys.entry(group(choice.family)).or_default().push(choice.key.clone());
        }
        let kept = self.working_on(&pre, step.slot, &mut base_keys)?;
        Ok(FocusStep { pre, before, after, groups, counts, base_keys, kept })
    }

    /// Finds for each claim what the step's hypotheses say of the messages it speaks of.
    fn focus(&mut self, cases: &mut [Case], pool: &[Fact], alive: &[bool], proving: &[bool], overflow: Overflow) -> Result<(), Halt> {
        let (system, goals) = (self.system, self.goals);
        let groups = system.world.mail.groups(&system.state);
        let whole: &[Case] = cases;
        let seen = self.each_step(|own, place| {
            let (step, case) = (&system.transitions[place], &whole[place]);
            let ctx = own.focus_step(step, &groups)?;
            let (mut extra_given, mut extra_spilled, mut extra_presumed) = (Vec::new(), Vec::new(), Vec::new());
            let mut lenses = Vec::with_capacity(goals.len());
            for (g, goal) in goals.iter().enumerate() {
                let mut among = if goal.lemma && goal.by.is_none() && !goal.pre_all { Among::Upto(g) } else if goal.lemma && goal.pre_all { Among::All } else { Among::Of(g) };
                if let (true, Among::Upto(_), Some(claim)) = (proving[g], among, case.claims[g]) {
                    let name = own.wants_all(step, claim);
                    if trail::is_vain(name) {
                        own.meter.note(trail::open(name));
                        among = Among::All;
                    }
                }
                lenses.push(if proving[g] {
                    own.focus_one((step, case, &ctx), g, (pool, alive), overflow, among, (&mut extra_given, &mut extra_spilled, &mut extra_presumed))?
                } else {
                    None
                });
            }
            Ok(Focused { lenses, given: extra_given, spilled: extra_spilled, presumed: extra_presumed })
        })?;
        for (case, found) in cases.iter_mut().zip(seen) {
            case.focus.extend(found.lenses);
            case.given.extend(found.given);
            case.spilled.extend(found.spilled);
            case.presumed.extend(found.presumed);
        }
        Ok(())
    }

    /// What a file calls the question whether a lemma follows at `step` from no later lemma, which is asked first.
    fn wants_all(&mut self, step: &Transition, claim: T) -> trail::Name {
        self.named(usize::MAX, &step.when, claim)
    }

    /// Finds what the hypotheses say of the messages that the questions about counts speak of.
    fn asides(&mut self, cases: &mut [Case], pool: &[Fact], overflow: Overflow) -> Result<(), Halt> {
        let system = self.system;
        let groups = system.world.mail.groups(&system.state);
        for (step, case) in system.transitions.iter().zip(cases).filter(|(_, case)| !case.sides.is_empty()) {
            let built = self.terms.len();
            let mut pre = system.state.clone();
            pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
            let before = watched(&mut self.terms, system, &pre);
            let mut keys = Keys::new();
            for choice in step.arrival.iter().flat_map(|a| &a.choices) {
                keys.entry(group(choice.family)).or_default().push(choice.key.clone());
            }
            let kept = self.working_on(&pre, step.slot, &mut keys)?;
            let mut roots: Vec<T> = case.sides.iter().flatten().map(|s| s.unless).collect();
            roots.extend(&step.when);
            named(&self.terms, &groups, &roots, &mut keys);
            let at = self.places(&roots, &[]);
            let Assumed { known, mut network, .. } = self.assumed(&pre, &roots, &mut keys, &at, overflow)?;
            network.extend(kept);
            let mut said = Vec::new();
            for (k, fact) in pool.iter().enumerate().filter(|(_, f)| f.said.is_some()) {
                said.push((k, instances(&mut self.terms, system, (&before, &pre), fact, &at, &keys).unwrap_or_default()));
            }
            case.aside = Some(Lens { keys, claim: None, known, stated: Vec::new(), said, network });
            self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
        }
        Ok(())
    }

    /// What the questions about counts at a step are judged against.
    fn beside(&self, case: &Case, alive: &[bool], proving: &[bool]) -> Vec<T> {
        let own = if proving.contains(&true) { case.given.len() } else { case.own };
        let given = case.given[..own].to_vec();
        let Some(lens) = &case.aside else { return self.hypotheses_base(case, given, alive, proving) };
        let mut out = given;
        out.extend(&lens.network);
        for k in (0..alive.len()).filter(|k| alive[*k] && !lens.said.iter().any(|(said, _)| said == k)) {
            out.extend(case.before[k].iter().flatten());
        }
        out.extend(lens.said.iter().filter(|(k, _)| alive[*k]).flat_map(|(_, all)| all));
        out.extend(lens.known.iter().zip(proving).filter(|(_, proving)| **proving).filter_map(|(t, _)| *t));
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn focus_one(
        &mut self,
        (step, case, ctx): (&Transition, &Case, &FocusStep<'_>),
        g: usize,
        (pool, alive): (&[Fact], &[bool]),
        overflow: Overflow,
        among: Among,
        (extra_given, extra_spilled, extra_presumed): (&mut Vec<T>, &mut Vec<Site>, &mut Vec<Site>),
    ) -> Result<Option<Lens>, Halt> {
        let system = self.system;
        let goal = &self.goals[g];
        let Chosen { skolems, partial, sought } = case.chosen[g].clone();
        let plain = goal.helper && skolems.is_empty() && !partial && !sought;
        let Some(says) = case.claims[g].filter(|t| !plain && self.terms.as_bool(*t) != Some(true)) else {
            return Ok(None);
        };
        let mut keys = ctx.base_keys.clone();
        let mut roots = vec![says];
        roots.extend(&step.when);
        named(&self.terms, ctx.groups, &roots, &mut keys);
        let asked = keys.clone();
        let at = self.places(&roots, &skolems);
        let Assumed { known, members, mut network, spilled } = self.assumed_with(&ctx.pre, ctx.groups, &ctx.counts, &roots, &mut keys, &at, overflow, among)?;
        network.extend(&ctx.kept);
        if overflow == Overflow::Excluded {
            network.extend(spilled.iter().filter(|(_, s)| s.reached == Reached::Always).map(|(_, s)| self.terms.not(s.when)));
            let partial = |g: &usize| case.chosen[*g].partial;
            extra_presumed.extend(spilled.into_iter().filter(|(g, _)| partial(g)).map(|(_, s)| s));
        }
        let mut says = says;
        if partial || sought {
            let mut among = self.terms.indexes(&known.iter().flatten().copied().collect::<Vec<T>>());
            among.extend(at.iter().chain(&members));
            among.sort_unstable();
            among.dedup();
            let old = (!goal.helper).then_some(&ctx.pre);
            let c = claim(system, &mut self.terms, (&step.next, old), goal, Reading::Claim(among), overflow, (&keys, &skolems))?;
            says = self.exact(c, overflow, goal, extra_given, extra_spilled);
        }
        let mut stated = Vec::new();
        let needs_next = self.goals[..g].iter().any(|earlier| earlier.lemma && goal.may_use(earlier));
        let next_place = needs_next.then(|| self.heard_slot(&step.next, overflow));
        for (e, earlier) in self.goals[..g].iter().enumerate() {
            stated.push(if earlier.lemma && goal.may_use(earlier) {
                Some(self.heard_in(next_place.expect("needs_next"), &step.next, e, &at, &keys, overflow)?.holds)
            } else {
                None
            });
        }
        let mut said = Vec::new();
        for (k, fact) in pool.iter().enumerate().filter(|(k, f)| alive[*k] && f.said.is_some()) {
            let terms = &mut self.terms;
            let mut all = instances(terms, system, (&ctx.before, &ctx.pre), fact, &at, &keys).unwrap_or_default();
            all.extend(instances(terms, system, (&ctx.after, &step.next), fact, &at, &asked).unwrap_or_default());
            said.push((k, all));
        }
        Ok(Some(Lens { keys, claim: Some(says), known, stated, said, network }))
    }

    /// Which of the claims `proving` the proof of claim `g` may use.
    fn usable(&self, g: usize, proving: &[bool]) -> Vec<bool> {
        proving.iter().zip(self.goals).map(|(p, other)| *p && self.goals[g].may_use(other)).collect()
    }

    /// Whether claims `g` and `h` may use the same claims, so that one solver holds them for both.
    fn alike(&self, g: usize, h: usize) -> bool {
        self.goals[g].by.is_none() && self.goals[h].by.is_none()
    }

    /// What claim `g` is judged against: everything that holds before the step, the guesses after
    /// it, and the lemmas after it that come before the claim and are not `lost`.
    fn against(&self, case: &Case, g: usize, alive: &[bool], proving: &[bool], lost: &BTreeSet<usize>) -> Vec<T> {
        let proving = &self.usable(g, proving)[..];
        let Some(Some(lens)) = case.focus.get(g) else {
            let mut out = self.hypotheses(case, case.given.clone(), alive, proving);
            out.extend(self.after(case, alive, proving, self.covers[g].is_none()));
            return out;
        };
        let spoken: BTreeSet<usize> = lens.said.iter().map(|(k, _)| *k).collect();
        let mut out = case.given.clone();
        out.extend(case.settled.iter().map(|s| s.gives));
        out.extend(&lens.network);
        for k in (0..alive.len()).filter(|k| alive[*k] && !spoken.contains(k)) {
            out.extend(case.before[k].iter().chain(&case.after[k]).flatten());
        }
        out.extend(lens.said.iter().filter(|(k, _)| alive[*k]).flat_map(|(_, all)| all));
        out.extend(lens.known.iter().enumerate().filter(|(h, _)| proving[*h]).filter_map(|(_, t)| *t));
        out.extend(lens.stated.iter().enumerate().filter(|(h, _)| proving[*h] && !lost.contains(h)).filter_map(|(_, t)| *t));
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        out
    }

    /// What `goal` says of `state`. A helper fact without a meaning there does not hold.
    fn stated_by(&mut self, state: &State, old: Option<&State>, goal: &Goal<'_>, reading: Reading, overflow: Overflow, at: At<'_>) -> Result<Claim, Halt> {
        match claim(self.system, &mut self.terms, (state, old), goal, reading, overflow, at) {
            Ok(c) => Ok(c),
            Err(_) if goal.helper => Ok(Claim { read: Vec::new(), holds: self.terms.bool(false), overflows: Vec::new(), spared: Vec::new(), panics: Vec::new(), skolems: Vec::new(), sought: false, tried: Vec::new(), unshown: false, unsettled: false, partial: false, used_cells: false }),
            Err(refusal) => Err(refusal.into()),
        }
    }

    /// Adds the messages that the process in `slot` works on in `state` to `keys`, and says that it
    /// received them.
    fn working_on(&mut self, state: &State, slot: usize, keys: &mut Keys) -> Result<Vec<T>, Halt> {
        if self.system.world.mail.families.is_empty() {
            return Ok(Vec::new());
        }
        let all = Eval::new(&self.system.world, &mut self.terms, state.clone()).working_on(slot)?;
        let mut out = Vec::new();
        for (family, key, received) in all {
            keys.entry(group(family)).or_default().push(key);
            out.push(received);
        }
        Ok(out)
    }

    /// What holds of the network of `state` by construction, at the messages in `keys`.
    fn network(&mut self, state: &State, keys: &Keys, roots: &[T]) -> Result<Vec<T>, Halt> {
        if self.system.world.mail.families.is_empty() {
            return Ok(Vec::new());
        }
        let place = self.heard_slot(state, Overflow::Wraps);
        self.network_in(place, state, keys, roots)
    }

    fn network_in(&mut self, place: usize, state: &State, keys: &Keys, roots: &[T]) -> Result<Vec<T>, Halt> {
        let world = &self.system.world;
        let mail = &world.mail;
        if mail.families.is_empty() {
            return Ok(Vec::new());
        }
        let families = mail.touched(world, &self.terms, state, roots, keys);
        let mut out = if self.mail_wraps {
            let mut computed = mail.consistent(world, &mut self.terms, state, keys, true);
            computed.retain(|t| self.terms.as_bool(*t) != Some(true));
            computed
        } else if let Some(cached) = self.heard[place].consistent.get(keys) {
            cached.clone()
        } else {
            let mut computed = mail.consistent(world, &mut self.terms, state, keys, false);
            computed.retain(|t| self.terms.as_bool(*t) != Some(true));
            self.heard[place].consistent.insert(keys.clone(), computed.clone());
            computed
        };
        let fam_key: Vec<usize> = families.iter().copied().collect();
        if self.mail_wraps {
            let mut computed = mail.balanced(world, &mut self.terms, state, &families, true);
            computed.retain(|t| self.terms.as_bool(*t) != Some(true));
            out.extend(computed);
        } else if let Some(cached) = self.heard[place].balanced.get(&fam_key) {
            out.extend(cached.iter().copied());
        } else {
            let mut computed = mail.balanced(world, &mut self.terms, state, &families, false);
            computed.retain(|t| self.terms.as_bool(*t) != Some(true));
            out.extend(computed.iter().copied());
            self.heard[place].balanced.insert(fam_key, computed);
        }
        let mut misses = Vec::new();
        for k in 0..mail.families.len() {
            for key in keys.get(&group(k)).into_iter().flatten() {
                if !self.heard[place].genuine.contains_key(&(k, key.clone())) {
                    misses.push((k, key.clone()));
                }
            }
        }
        if !misses.is_empty() {
            let mut e = Eval::new(world, &mut self.terms, state.clone());
            let mut fresh = Vec::with_capacity(misses.len());
            for (k, key) in misses {
                let mut computed = e.genuine(k, &key, 0)?;
                computed.retain(|t| e.terms.as_bool(*t) != Some(true));
                fresh.push(((k, key), computed));
            }
            for (k, v) in fresh {
                self.heard[place].genuine.insert(k, v);
            }
        }
        for k in 0..mail.families.len() {
            for key in keys.get(&group(k)).into_iter().flatten() {
                if let Some(cached) = self.heard[place].genuine.get(&(k, key.clone())) {
                    out.extend(cached.iter().copied());
                }
            }
        }
        Ok(out)
    }

    /// Only a claim without quantifiers is evaluated just as a run would, so only that may lend the
    /// others that no state overflows in it. Of one with quantifiers each part already says nothing
    /// once it overflows.
    fn exact(&mut self, claim: Claim, overflow: Overflow, goal: &Goal<'_>, given: &mut Vec<T>, spilled: &mut Vec<Site>) -> T {
        let over: Vec<T> = claim.overflows.iter().map(|s| s.when).collect();
        let over = self.terms.or(&over);
        let fine = self.terms.not(over);
        spilled.extend(claim.spared);
        if overflow == Overflow::Excluded && !goal.helper && quantifiers(self.system, goal) == 0 {
            spilled.extend(claim.overflows);
            given.push(fine);
            return claim.holds;
        }
        self.terms.and(&[claim.holds, fine])
    }

    fn start(&mut self, pool: &[Fact], overflow: Overflow) -> Result<Case, Halt> {
        let system = self.system;
        let mut given = system.shape.clone();
        given.extend(&system.starts);
        for site in &system.start_sites {
            if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                given.push(self.terms.not(site.when));
            }
        }
        let (mut claims, mut spilled) = (Vec::new(), Vec::new());
        for goal in self.goals {
            claims.push(if goal.step {
                None
            } else {
                let generic = self.generic.clone();
                let mut c = self.stated_by(&system.init, None, goal, Reading::Claim(Vec::new()), overflow, (&generic, &[]))?;
                if c.sought {
                    let mut among = self.terms.indexes(&[c.holds]);
                    among.extend(&c.skolems);
                    among.extend([self.terms.bv(64, 0), self.terms.bv(64, 1)]);
                    c = self.stated_by(&system.init, None, goal, Reading::Claim(among), overflow, (&generic, &c.skolems))?;
                }
                Some(self.exact(c, overflow, goal, &mut given, &mut spilled))
            });
        }
        let fresh = self.cells();
        let implied = vec![None; self.goals.len()];
        let after = watched(&mut self.terms, system, &system.init);
        let (counts, tallies) = self.counted(pool, (&after, &system.init), &implied);
        let terms = &mut self.terms;
        let generic = &self.generic;
        Ok(Case {
            own: given.len(),
            given,
            before: vec![None; pool.len()],
            after: pool.iter().map(|g| shown(terms, system, None, (&after, &system.init), g, &fresh, generic)).collect(),
            counts,
            tallies,
            implied,
            claims,
            known: vec![None; self.goals.len()],
            focus: Vec::new(),
            chosen: Vec::new(),
            network: Vec::new(),
            keys: Keys::new(),
            spilled,
            presumed: Vec::new(),
            at: fresh,
            risky: Vec::new(),
            sides: Vec::new(),
            denied: BTreeSet::new(),
            settled: Vec::new(),
            aside: None,
        })
    }

    pub fn solver(&self) -> Result<Solver, Halt> {
        let spare = self.solvers.lock().unwrap().pop();
        let mut z3 = spare.map_or_else(|| Solver::start(self.meter.guard()), Ok)?;
        z3.alone = Alone::Shown;
        z3.brisk = self.meter.is_brisk();
        Ok(z3)
    }

    /// One whose answers only choose what to look at next. No verdict may rest on them.
    pub fn guide(&self) -> Result<Solver, Halt> {
        let mut z3 = self.solver()?;
        z3.alone = Alone::Any;
        Ok(z3)
    }

    fn is_apart(&self, g: usize) -> bool {
        self.only.as_ref().is_some_and(|few| !few.contains(&g))
    }

    fn hypotheses_base(&self, case: &Case, given: Vec<T>, alive: &[bool], proving: &[bool]) -> Vec<T> {
        let mut out = given;
        out.extend(&case.network);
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

    fn hypotheses(&self, case: &Case, given: Vec<T>, alive: &[bool], proving: &[bool]) -> Vec<T> {
        self.hypotheses_sourced(case, given, alive, proving, None).0
    }

    /// The same as [`Self::hypotheses`], and for each term the guesses whose before-instances it
    /// came from: a term of several is gone only when every one of them has fallen. With `only`,
    /// the before-instances of guesses outside it are left out: what follows from fewer follows
    /// from all, and what does not only costs a guess.
    fn hypotheses_sourced(&self, case: &Case, mut given: Vec<T>, alive: &[bool], proving: &[bool], only: Option<&BTreeSet<usize>>) -> (Vec<T>, Vec<Vec<usize>>) {
        given.extend(case.settled.iter().map(|s| s.gives));
        let mut src: Vec<(T, Option<usize>)> = given.into_iter().map(|t| (t, None)).collect();
        src.extend(case.network.iter().map(|t| (*t, None)));
        for (k, before) in case.before.iter().enumerate() {
            if let (true, Some(before)) = (alive[k], before) {
                if only.is_some_and(|only| !only.contains(&k)) {
                    continue;
                }
                src.extend(before.iter().map(|t| (*t, Some(k))));
            }
        }
        for (g, known) in case.known.iter().enumerate() {
            if let (true, Some(known)) = (proving[g], known) {
                src.push((*known, None));
            }
        }
        src.sort_unstable();
        let (mut terms, mut srcs): (Vec<T>, Vec<Vec<usize>>) = (Vec::new(), Vec::new());
        for (t, s) in src {
            if terms.last() == Some(&t) {
                if let Some(k) = s {
                    let last = srcs.last_mut().unwrap();
                    if !last.contains(&k) {
                        last.push(k);
                    }
                }
            } else {
                terms.push(t);
                srcs.push(s.into_iter().collect());
            }
        }
        let mut kept = (Vec::new(), Vec::new());
        for (t, s) in terms.into_iter().zip(srcs) {
            if self.terms.as_bool(t) != Some(true) {
                kept.0.push(t);
                kept.1.push(s);
            }
        }
        kept
    }

    /// Settles for each step what holds of its counts under the claims and guesses that are left, and
    /// returns the steps for which that changed.
    fn discharge(&mut self, cases: &mut [Case], alive: &[bool], proving: &[bool]) -> Result<BTreeSet<usize>, Halt> {
        if cases.iter().all(|c| c.sides.is_empty()) {
            return Ok(BTreeSet::new());
        }
        let mut changed = BTreeSet::new();
        let mut z3 = self.solver()?;
        for (idx, case) in cases.iter_mut().enumerate() {
            if case.sides.is_empty() {
                continue;
            }
            let hypotheses = self.beside(case, alive, proving);
            z3.reset()?;
            let mut declared = Set::default();
            self.assume(&mut z3, &hypotheses, &mut declared)?;
            let mut bounds = Vec::new();
            for group in &case.sides {
                for side in group {
                    if case.denied.contains(side) {
                        continue;
                    }
                    let never = self.terms.not(side.unless);
                    self.doubt(&mut z3, &[never], &mut declared)?;
                    let verdict = z3.check_aside(self.meter)?;
                    z3.send("(pop)\n")?;
                    if verdict == Verdict::Unsat {
                        bounds.push(*side);
                        break;
                    }
                    case.denied.insert(*side);
                }
            }
            if case.settled != bounds {
                case.settled = bounds;
                changed.insert(idx);
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(changed)
    }

    /// What the facts that stand say of the state after, and with `all` the goals that count too.
    /// No goal that counts may rest on those.
    fn after(&self, case: &Case, alive: &[bool], proving: &[bool], all: bool) -> Vec<T> {
        let facts = (0..alive.len()).filter(|k| alive[*k]).flat_map(|k| case.says(k).iter().copied());
        let goals = case.tallies.iter().zip(proving).filter(|(_, proving)| all && **proving).filter_map(|(t, _)| *t);
        facts.chain(goals).filter(|t| self.terms.as_bool(*t) != Some(true)).collect()
    }

    fn assume(&self, z3: &mut Solver, all: &[T], declared: &mut Set) -> Result<(), Halt> {
        let mut text = String::new();
        for t in all {
            self.terms.declare(*t, declared, &mut text);
            text.push_str(&format!("(assert {})\n", self.terms.text(*t)));
        }
        z3.send(&text)
    }

    fn refute(&self, z3: &mut Solver, any: &[T], declared: &mut Set) -> Result<Verdict, Halt> {
        self.doubt(z3, any, declared)?;
        z3.check(self.meter)
    }

    /// Says in a scope of its own that one of `any` is false.
    fn doubt(&self, z3: &mut Solver, any: &[T], declared: &mut Set) -> Result<(), Halt> {
        let mut text = String::new();
        for t in any {
            self.terms.declare(*t, declared, &mut text);
        }
        z3.send(&text)?;
        let parts: Vec<String> = any.iter().map(|t| format!("(not {})", self.terms.text(*t))).collect();
        z3.send(&format!("(push)\n(assert (or false {}))\n", parts.join(" ")))
    }

    /// Those of `goals` that z3 agrees follow, asked about all at once. They share what was `assumed`, which is
    /// so many hypotheses.
    fn together(&mut self, z3: &mut Solver, case: &Case, goals: &[usize], (assumed, declared): (usize, &mut Set)) -> Result<BTreeSet<usize>, Halt> {
        let mut held: Vec<(usize, T)> = Vec::new();
        for (g, t) in goals.iter().filter_map(|g| Some((*g, case.claims[*g]?))) {
            self.doubt(z3, &[t], declared)?;
            if z3.seems(self.meter)? == Some(Verdict::Unsat) {
                held.push((g, t));
            }
            z3.send("(pop)\n")?;
        }
        if held.len() < 2 {
            return Ok(BTreeSet::new());
        }
        let claims: Vec<T> = held.iter().map(|h| h.1).collect();
        let known: Vec<T> = case.given.iter().chain(&claims).copied().collect();
        let no = self.terms.bool(false);
        let name = self.named(assumed, &known, no);
        if trail::is_vain(name) {
            self.meter.note(trail::open(name));
            return Ok(BTreeSet::new());
        }
        self.doubt(z3, &claims, declared)?;
        let work = z3.work;
        let verdict = z3.check_once(self.meter)?;
        if verdict == Verdict::Unknown && trail::is_costly(z3.work - work) {
            self.meter.note(trail::open(name));
        }
        z3.send("(pop)\n")?;
        Ok(if verdict == Verdict::Unsat { held.into_iter().map(|h| h.0).collect() } else { BTreeSet::new() })
    }

    /// The facts among `wanted` that `hypotheses` do not imply. A meter with less than `floor`
    /// left ends the asking early, as the work limit does, so the attempt keeps a share.
    fn unproved(&self, z3: &mut Solver, hypotheses: &[T], wanted: &[(usize, T)], floor: u64) -> Result<BTreeSet<usize>, Halt> {
        let mut lost = BTreeSet::new();
        let alone = !self.system.world.mail.families.is_empty();
        z3.reset()?;
        let mut declared = Set::default();
        if !alone {
            self.assume(z3, hypotheses, &mut declared)?;
        }
        let mut pending: VecDeque<Vec<(usize, T)>> = wanted.chunks(400).map(<[_]>::to_vec).collect();
        while let Some(mut batch) = pending.pop_front() {
            batch.retain(|(k, _)| !lost.contains(k));
            if batch.is_empty() {
                continue;
            }
            if floor > 0 && self.meter.left() < floor {
                return Err(Halt::Work);
            }
            let terms: Vec<T> = batch.iter().map(|(_, t)| *t).collect();
            if alone {
                if let Some(broken) = self.refuted_by_numbers(z3, hypotheses, &terms)? {
                    if !broken.is_empty() {
                        lost.extend(broken.into_iter().map(|k| batch[k].0));
                        pending.push_front(batch);
                    }
                    continue;
                }
            }
            let verdict = if alone {
                self.follow(z3, hypotheses, &terms, if terms.len() > 2 { Ask::Most } else { Ask::Many })?
            } else {
                self.refute(z3, &terms, &mut declared)?
            };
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
            if !alone {
                z3.send("(pop)\n")?;
            }
        }
        Ok(lost)
    }

    /// The same as [`Self::unproved`], but no question bit-blasts, and the hypotheses are named,
    /// so that an answer says which of them it rests on. Also returns the guesses whose
    /// before-instances any answer used: a guess not among them may fall without asking again.
    fn unproved_shallow(&self, z3: &mut Solver, hyps: &[T], srcs: &[Vec<usize>], wanted: &[(usize, T)], floor: u64) -> Result<(BTreeSet<usize>, BTreeSet<usize>), Halt> {
        let mut lost = BTreeSet::new();
        let mut used = BTreeSet::new();
        z3.reset()?;
        let mut declared = Set::default();
        let mut text = String::from("(set-option :produce-unsat-cores true)\n");
        for t in hyps {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        for (n, t) in hyps.iter().enumerate() {
            text.push_str(&format!("(assert (! {} :named h{n}))\n", self.terms.text(*t)));
        }
        z3.send(&text)?;
        let mut pending: VecDeque<Vec<(usize, T)>> = wanted.chunks(400).map(<[_]>::to_vec).collect();
        while let Some(mut batch) = pending.pop_front() {
            batch.retain(|(k, _)| !lost.contains(k));
            if batch.is_empty() {
                continue;
            }
            if floor > 0 && self.meter.left() < floor {
                return Err(Halt::Work);
            }
            let terms: Vec<T> = batch.iter().map(|(_, t)| *t).collect();
            self.doubt(z3, &terms, &mut declared)?;
            match z3.check_shallow(self.meter)? {
                Verdict::Unsat => match z3.core()? {
                    Some(core) => used.extend(core.into_iter().flat_map(|n| srcs.get(n).into_iter().flatten().copied())),
                    // Without a core, a proof keeps every fact.
                    None => used.extend(srcs.iter().flatten().copied()),
                },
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
        Ok((lost, used))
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

    /// Drops guesses until those left hold at the start and across every step. Nothing needs to
    /// prove a guess while one of those that `covers` lists for it stands, nor any of the first `firm`,
    /// which hold with no other's help. A meter with less than `floor` left ends the asking early:
    /// the guesses not proved by then fall, and every guess whose proof named one of those falls
    /// with them, so what stands still holds. With `shallow` no question bit-blasts.
    #[allow(clippy::too_many_arguments)]
    fn settle(&mut self, start: &Case, cases: &mut [Case], alive: &mut [bool], covers: &[Vec<usize>], proving: &[bool], firm: usize, floor: u64, shallow: bool) -> Result<(), Halt> {
        for case in cases.iter().chain([start]) {
            for (k, after) in case.after.iter().enumerate() {
                alive[k] &= after.is_some();
            }
        }
        for (k, before) in cases.iter().flat_map(|c| c.before.iter().enumerate()) {
            alive[k] &= before.is_some();
        }
        let mut active = standing(alive, covers);
        self.discharge(cases, &active, proving)?;
        let mut check: Vec<Option<usize>> = std::iter::once(None).chain((0..cases.len()).map(Some)).collect();
        // Once nothing more falls, z3 has to agree about every step. A shallow settle asks a
        // solver it may trust from the start: the cheap one peels no guess whose proof it cannot
        // show, and only shown proofs tell a later fall what not to ask again.
        let mut guided = !shallow;
        // The steps whose wanted guesses a solver that may be trusted has agreed to since they were
        // last asked. Only such a verdict may keep a guess; one that chose what to look at may not.
        let mut verified = vec![false; cases.len() + 1];
        // The guesses that each step's trusted answers rested on. One of them falling asks the step
        // again; any other fall leaves it agreed to.
        let mut relied_on: Vec<Option<BTreeSet<usize>>> = vec![None; cases.len() + 1];
        loop {
            let next = AtomicUsize::new(0);
            let shared: &[bool] = &active;
            let this: &Self = self;
            let cases_ref: &[Case] = &*cases;
            let depleted = AtomicBool::new(false);
            let finished: Mutex<BTreeSet<usize>> = Mutex::new(BTreeSet::new());
            let relied: Mutex<Vec<(usize, BTreeSet<usize>)>> = Mutex::new(Vec::new());
            let found: Vec<Result<BTreeSet<usize>, Halt>> = std::thread::scope(|scope| {
                let (check, next, depleted, finished, relied, relied_on) = (&check, &next, &depleted, &finished, &relied, &relied_on);
                let workers: Vec<_> = (0..WORKERS.min(check.len()))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut z3 = if guided { this.guide() } else { this.solver() }?;
                            let mut lost = BTreeSet::new();
                            while let Some(slot) = check.get(next.fetch_add(1, Relaxed)) {
                                let case = slot.map_or(start, |i| &cases_ref[i]);
                                let mut wanted = this.wanted(case, shared);
                                wanted.retain(|(k, _)| *k >= firm);
                                if wanted.is_empty() {
                                    finished.lock().unwrap().insert(slot.unwrap_or(cases_ref.len()));
                                    continue;
                                }
                                if depleted.load(Relaxed) || (floor > 0 && this.meter.left() < floor) {
                                    // What was never asked did not stand. The attempt keeps a share.
                                    depleted.store(true, Relaxed);
                                    lost.extend(wanted.iter().map(|(k, _)| *k));
                                    continue;
                                }
                                if slot.is_some() && proving.contains(&true) && !this.system.world.mail.families.is_empty() {
                                    let mut bare = case.given[..case.own].to_vec();
                                    for (k, before) in case.before.iter().enumerate() {
                                        if let (true, Some(before)) = (shared[k], before) {
                                            bare.extend(before);
                                        }
                                    }
                                    bare.sort_unstable();
                                    bare.dedup();
                                    bare.retain(|t| this.terms.as_bool(*t) != Some(true));
                                    let terms: Vec<T> = wanted.iter().map(|(_, t)| *t).collect();
                                    if matches!(this.refuted_by_numbers(&mut z3, &bare, &terms)?, Some(ref broken) if broken.is_empty())
                                        || this.follow(&mut z3, &bare, &terms, Ask::Glance)? == Verdict::Unsat
                                    {
                                        finished.lock().unwrap().insert(slot.unwrap_or(cases_ref.len()));
                                        continue;
                                    }
                                }
                                let own = if proving.contains(&true) { case.given.len() } else { case.own };
                                if shallow {
                                    // After the first sweep, what a step's proofs used is all they
                                    // may use again: the script a check pays for shrinks to it.
                                    let only = relied_on.get(slot.unwrap_or(cases_ref.len())).and_then(|r| r.as_ref());
                                    let (hyps, srcs) = this.hypotheses_sourced(case, case.given[..own].to_vec(), shared, proving, only);
                                    match this.unproved_shallow(&mut z3, &hyps, &srcs, &wanted, floor) {
                                        Ok((l, u)) => {
                                            lost.extend(l);
                                            relied.lock().unwrap().push((slot.unwrap_or(cases_ref.len()), u));
                                            finished.lock().unwrap().insert(slot.unwrap_or(cases_ref.len()));
                                        }
                                        Err(Halt::Work) if floor > 0 => {
                                            depleted.store(true, Relaxed);
                                            lost.extend(wanted.iter().map(|(k, _)| *k));
                                        }
                                        Err(halt) => return Err(halt),
                                    }
                                } else {
                                    let hypotheses = this.hypotheses(case, case.given[..own].to_vec(), shared, proving);
                                    match this.unproved(&mut z3, &hypotheses, &wanted, floor) {
                                        Ok(l) => {
                                            lost.extend(l);
                                            finished.lock().unwrap().insert(slot.unwrap_or(cases_ref.len()));
                                        }
                                        Err(Halt::Work) if floor > 0 => {
                                            depleted.store(true, Relaxed);
                                            lost.extend(wanted.iter().map(|(k, _)| *k));
                                        }
                                        Err(halt) => return Err(halt),
                                    }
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
            {
                let done = finished.lock().unwrap();
                for slot in &check {
                    verified[slot.unwrap_or(cases.len())] = done.contains(&slot.unwrap_or(cases.len())) && !guided;
                }
                if !guided {
                    for (slot, used) in relied.lock().unwrap().drain(..) {
                        relied_on[slot] = Some(used);
                    }
                }
            }

            if depleted.load(Relaxed) {
                // The asking ended early. Every guess a step still wanted but no trusted solver
                // agreed to falls, and every guess whose own standing named one of those falls
                // with it, since its proof may have rested on the one that fell.
                let all: Vec<&Case> = [start].into_iter().chain(cases.iter()).collect();
                let mut dropped: BTreeSet<usize> = lost.iter().copied().collect();
                for (idx, case) in all.iter().enumerate() {
                    if !verified[idx] {
                        dropped.extend(self.wanted(case, &active).into_iter().map(|(k, _)| k).filter(|k| *k >= firm));
                    }
                }
                loop {
                    let mut grew = false;
                    for (idx, case) in all.iter().enumerate() {
                        if verified[idx] && dropped.iter().any(|&d| self.takes(&relied_on, idx, case, d)) {
                            verified[idx] = false;
                            dropped.extend(self.wanted(case, &active).into_iter().map(|(k, _)| k).filter(|k| *k >= firm));
                            grew = true;
                        }
                    }
                    if !grew {
                        break;
                    }
                }
                // What a step's counts were shown to do may have rested on a guess that fell.
                for (idx, case) in cases.iter_mut().enumerate() {
                    if dropped.iter().any(|&d| self.takes(&relied_on, idx, case, d)) {
                        case.settled = Vec::new();
                    }
                }
                if super::solver::tracing() {
                    eprintln!("danger prove: the guesses' share ran out; {} of {} stand", alive.iter().zip(0..).filter(|(a, k)| **a && !dropped.contains(k)).count(), alive.len());
                }
                for &k in &dropped {
                    alive[k] = false;
                }
                return Ok(());
            }
            if lost.is_empty() && !std::mem::take(&mut guided) {
                return Ok(());
            }
            if lost.is_empty() {
                check = std::iter::once(None).chain((0..cases.len()).map(Some)).collect();
                continue;
            }
            for &k in &lost {
                alive[k] = false;
            }
            let before = std::mem::replace(&mut active, standing(alive, covers));
            let shrunk = self.discharge(cases, &active, proving)?;
            if active.iter().zip(&before).any(|(now, before)| *now && !before) {
                check = std::iter::once(None).chain((0..cases.len()).map(Some)).collect();
                continue;
            }
            check = cases
                .iter()
                .enumerate()
                .filter(|(idx, case)| shrunk.contains(idx) || lost.iter().any(|k| self.takes(&relied_on, *idx, case, *k)))
                .map(|(idx, _)| Some(idx))
                .collect();
        }
    }

    /// Whether the steps of `case` were checked with the help of guess `k`.
    fn matters(&self, case: &Case, k: usize) -> bool {
        case.before[k].iter().flatten().any(|t| self.terms.as_bool(*t) != Some(true))
    }

    /// What a fall of guess `k` takes from the step `idx`: with cores, whether one of its answers
    /// rested on the guess; without, whether it may have.
    fn takes(&self, relied_on: &[Option<BTreeSet<usize>>], idx: usize, case: &Case, k: usize) -> bool {
        match relied_on.get(idx).and_then(|r| r.as_ref()) {
            Some(used) => used.contains(&k),
            None => self.matters(case, k),
        }
    }

    /// The goals that do not follow. With `names`, each says at which step, unless the attempt ends at
    /// the first of them.
    pub fn broken(
        &mut self,
        start: &Case,
        cases: &mut [Case],
        (pool, alive, proving): (&[Fact], &[bool], &[bool]),
        overflow: Overflow,
        names: Option<(&Names, Say)>,
    ) -> Result<Vec<(usize, Failure)>, Halt> {
        let mut out: BTreeMap<usize, Failure> = BTreeMap::new();
        let mut at: BTreeMap<usize, usize> = BTreeMap::new();
        let ends: Vec<T> = self.system.start_sites.iter().filter(|s| s.kind.ends()).map(|s| s.when).collect();
        let mut z3 = self.solver()?;
        let mut asked_ahead = false;
        // The claims that are asked with all lemmas from the start, by the place of the step.
        let mut wide: BTreeSet<(usize, usize)> = BTreeSet::new();
        // What was shown ahead, which stands as long as every claim that it rests on does.
        let mut shown = BTreeMap::new();
        self.terms.settle();
        self.lessons = ask::Lessons::over(&self.terms, self.goals.len());
        let first = names.map(|(_, say)| say).filter(|say| *say != Say::Steps);
        if self.foretold == Foretold::Lines {
            // The questions about them name these terms, whoever makes them.
            for risk in ahead::risks(self.system, start, cases) {
                for site in risk.all() {
                    self.terms.not(site.when);
                }
            }
        }
        // An attempt that ends at the first claim that fails mostly does so soon.
        if self.foretold == Foretold::Nothing && first != Some(Say::First) && cases.iter().any(|case| (0..self.goals.len()).any(|g| proving[g] && self.widens(case, g))) {
            asked_ahead = true;
            for _ in 0..WIDER {
                self.terms.settle();
                let all: Vec<&Case> = [start].into_iter().chain(cases.iter()).collect();
                let (held, narrow) = self.ask_ahead(&ahead::Checked { all: &all, alive, proving, first, wide: &wide }, 0);
                let built = self.terms.len();
                let mut more = false;
                for (n, g) in narrow {
                    let groups = self.system.world.mail.groups(&self.system.state);
                    let step = &self.system.transitions[n - 1];
                    let ctx = self.focus_step(step, &groups)?;
                    let (mut extra_given, mut extra_spilled, mut extra_presumed) = (Vec::new(), Vec::new(), Vec::new());
                    let all = self.focus_one((step, &cases[n - 1], &ctx), g, (pool, alive), overflow, Among::All, (&mut extra_given, &mut extra_spilled, &mut extra_presumed))?;
                    let case = &mut cases[n - 1];
                    case.given.extend(extra_given);
                    case.spilled.extend(extra_spilled);
                    case.presumed.extend(extra_presumed);
                    if let Some(all) = all {
                        case.focus[g] = Some(all);
                        more |= wide.insert((n, g));
                    }
                }
                self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
                if !more {
                    shown = held;
                    break;
                }
            }
        }
        self.foretold_open = None;
        let mut foretold_open = None;
        'all: for n in 0..=cases.len() {
            if !asked_ahead && z3.missed() {
                self.terms.settle();
                let all: Vec<&Case> = [start].into_iter().chain(cases.iter()).collect();
                let (now, cases): (&Search<'_, '_>, &[Case]) = (self, cases);
                let checked = ahead::Checked { all: &all, alive, proving, first, wide: &wide };
                let (ahead_shown, ahead_open) = std::thread::scope(|scope| {
                    let open_handle = match self.foretold {
                        Foretold::Nothing => None,
                        Foretold::Lines => Some(scope.spawn(|| self.open_ahead(&ahead::risks(self.system, start, cases), &BTreeSet::new(), alive, proving))),
                        Foretold::Builtins { deadlock } => {
                            scope.spawn(move || {
                                let meter = now.meter.apart(now.meter.left());
                                let mut own = now.apart(&meter);
                                own.generic.clone_from(&now.generic);
                                own.names = names.map(|(names, _)| names.clone()).unwrap_or_else(|| Names::new(now.system));
                                drop(own.builtins(start, cases, pool, alive, proving, overflow, deadlock));
                            });
                            None
                        }
                    };
                    (self.ask_ahead(&checked, n).0, open_handle.and_then(|h| h.join().ok().flatten()))
                });
                shown = ahead_shown;
                foretold_open = ahead_open;
                asked_ahead = true;
            }
            let step = n.checked_sub(1).map(|k| &self.system.transitions[k]);
            let mut declared = Set::default();
            let mut ready = false;
            let mut told = false;
            let mut assumed = 0;
            // The claim whose hypotheses the solver holds.
            let mut held: Option<usize> = None;
            let order = self.order(if n == 0 { start } else { &cases[n - 1] });
            // The claims that were asked about at once, and those of them that hold.
            let (mut grouped, mut sure) = (BTreeSet::new(), BTreeSet::new());
            for &g in &order {
                let goal = &self.goals[g];
                let case = if n == 0 { start } else { &cases[n - 1] };
                let Some(t) = case.claims[g] else { continue };
                if !proving[g] || self.is_apart(g) || goal.given || out.contains_key(&g) || self.terms.as_bool(t) == Some(true) {
                    continue;
                }
                if out.is_empty() {
                    if let Some((used, spent)) = shown.remove(&(n, g)).filter(|(_, spent)| spent.spent() <= self.meter.left()) {
                        self.meter.charge(spent.spent())?;
                        self.meter.absorb(&spent);
                        if let Some(step) = step.filter(|_| wide.contains(&(n, g))) {
                            let name = self.wants_all(step, t);
                            self.meter.note(trail::open(name));
                        }
                        (ready, told, held) = (false, false, None);
                        self.lessons.learn(g, used.as_deref().unwrap_or_default());
                        drop(self.rested.remove(&(n, g)));
                        self.rested.extend(used.map(|used| ((n, g), used)));
                        continue;
                    }
                }
                let mut real = step.is_none() && !self.system.start_drawn;
                // It fails only if nothing but what the proof looks at counts.
                let mut unfound = false;
                let mut work_limited = false;
                let verdict = if self.singly(case, g) {
                    (ready, told, held) = (false, false, None);
                    let lost: BTreeSet<usize> = out.keys().copied().collect();
                    let others = self.against(case, g, alive, proving, &lost);
                    let (mut verdict, mut used) = self.focused(&mut z3, case, g, &others)?;
                    // A lemma focused only on earlier lemmas falls back to mutual induction if needed.
                    if let Some(step) = step.filter(|_| wide.contains(&(n, g)) && verdict == Verdict::Unsat) {
                        let name = self.wants_all(step, t);
                        self.meter.note(trail::open(name));
                    } else if verdict != Verdict::Unsat && !wide.contains(&(n, g)) && self.widens(case, g) {
                        if let Some(step) = step {
                            let built = self.terms.len();
                            let groups = self.system.world.mail.groups(&self.system.state);
                            let ctx = self.focus_step(step, &groups)?;
                            let (mut extra_given, mut extra_spilled, mut extra_presumed) = (Vec::new(), Vec::new(), Vec::new());
                            let wide = self.focus_one((step, &cases[n - 1], &ctx), g, (pool, alive), overflow, Among::All, (&mut extra_given, &mut extra_spilled, &mut extra_presumed))?;
                            cases[n - 1].given.extend(extra_given);
                            cases[n - 1].spilled.extend(extra_spilled);
                            cases[n - 1].presumed.extend(extra_presumed);
                            if let Some(wide) = wide {
                                self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
                                cases[n - 1].focus[g] = Some(wide);
                                let case = &cases[n - 1];
                                let others = self.against(case, g, alive, proving, &lost);
                                (verdict, used) = self.focused(&mut z3, case, g, &others)?;
                                if verdict == Verdict::Unsat {
                                    let name = self.wants_all(step, t);
                                    self.meter.note(trail::open(name));
                                }
                            }
                        }
                    }
                    self.lessons.learn(g, used.as_deref().unwrap_or_default());
                    drop(self.rested.remove(&(n, g)));
                    self.rested.extend(used.map(|used| ((n, g), used)));
                    verdict
                } else {
                    if held.is_some_and(|h| h != g && !self.alike(g, h)) {
                        (ready, told) = (false, false);
                    }
                    held = Some(g);
                    if !ready {
                        let lost = out.keys().copied().collect();
                        let hypotheses = self.against(case, g, alive, proving, &lost);
                        z3.reset()?;
                        declared.clear();
                        self.assume(&mut z3, &hypotheses, &mut declared)?;
                        assumed = hypotheses.len();
                        ready = true;
                    }
                    if !told && self.covers[g].is_none() {
                        self.assume(&mut z3, &self.after(case, alive, &self.usable(g, proving), true), &mut declared)?;
                        told = true;
                    }
                    if grouped.insert(g) {
                        let open = |h: &usize| proving[*h] && !self.is_apart(*h) && !out.contains_key(h) && case.claims[*h].is_some_and(|t| self.terms.as_bool(t) != Some(true));
                        let like = |h: &usize| (*h == g || self.alike(g, *h)) && !self.singly(case, *h) && self.covers[*h].is_none() == self.covers[g].is_none();
                        let all: Vec<usize> = order.iter().copied().filter(|h| open(h) && like(h)).collect();
                        sure.extend(self.together(&mut z3, case, &all, (assumed, &mut declared))?);
                        grouped.extend(all);
                    }
                    if sure.contains(&g) {
                        continue;
                    }
                    let mut verdict = self.refute(&mut z3, &[t], &mut declared)?;
                    if verdict == Verdict::Unknown && step.is_some() {
                        // A step ask that the ladder gave up on is asked once more with every
                        // rung doubled, while the meter pays for it, before the proof calls the
                        // step one it could not rule out.
                        z3.send(&format!("(push)\n(assert (or false (not {})))\n", self.terms.text(t)))?;
                        verdict = match z3.check_doubled(self.meter) {
                            Err(Halt::Work) => {
                                work_limited = true;
                                Verdict::Unknown
                            }
                            other => other?,
                        };
                        z3.send("(pop)\n")?;
                    }
                    z3.send("(pop)\n")?;
                    real &= verdict == Verdict::Sat;
                    if let Some((exactly, _)) = real.then(|| self.exactly(g, t, step)).flatten() {
                        real = self.refute(&mut z3, &[exactly], &mut declared)? == Verdict::Sat;
                        unfound = !real;
                        z3.send("(pop)\n")?;
                    }
                    if real && !ends.is_empty() {
                        let unless: Vec<T> = ends.iter().copied().chain([t]).collect();
                        let begins = self.terms.or(&unless);
                        real = self.refute(&mut z3, &[begins], &mut declared)? == Verdict::Sat;
                        z3.send("(pop)\n")?;
                    }
                    verdict
                };
                let failure = match verdict {
                    Verdict::Unsat => None,
                    Verdict::Unknown => {
                        let cause = Some(if work_limited { danger_rt::claims::Cause::WorkLimit } else { danger_rt::claims::Cause::GaveUp });
                        let reason = format!("z3 gave up on it{}{}", self.during(step), self.giveup_hint(step, t));
                        Some(Failure { round: 0, real: false, reached: false, reason, example: None, stuck: None, cause, values: Vec::new(), movers: Vec::new(), contradicted_lemmas: Vec::new() })
                    }
                    Verdict::Sat => {
                        let reason = match step {
                            None if unfound => UNFOUND.to_owned(),
                            None if !real => "it does not hold in an initial state, though a panic or overflow there may keep any run from reaching it".to_owned(),
                            None => "it does not hold in every initial state".to_owned(),
                            Some(_) if goal.step => format!("a step breaks it{}", self.during(step)),
                            Some(_) => format!("it is not inductive{}", self.during(step)),
                        };
                        Some(Failure { round: 0, real, reached: real, reason, example: None, stuck: None, cause: None, values: Vec::new(), movers: Vec::new(), contradicted_lemmas: Vec::new() })
                    }
                };
                if let Some(failure) = failure {
                    if super::solver::tracing() {
                        eprintln!("danger prove: open: `{}`: {}", goal.name, failure.reason);
                    }
                    if !failure.reason.starts_with("z3 gave up") {
                        at.insert(g, n);
                    }
                    out.insert(g, failure);
                    if first == Some(Say::Every) || first.is_some() && !goal.helper {
                        break 'all;
                    }
                }
            }
        }
        let lost: BTreeSet<usize> = out.keys().copied().collect();
        if out.is_empty() {
            self.foretold_open = foretold_open;
        } else {
            self.foretold_open = None;
        }
        let abandoned = |say: Say| say == Say::Every || say == Say::First && out.keys().any(|g| !self.goals[*g].helper);
        if let Some((names, _)) = names.filter(|(_, say)| !abandoned(*say)) {
            for (g, failure) in &mut out {
                let Some((case, claim)) = at.get(g).and_then(|n: &usize| {
                    let case = if *n == 0 { start } else { &cases[*n - 1] };
                    let claim = case.focus.get(*g).and_then(|l| l.as_ref()?.claim).or(case.claims[*g])?;
                    Some((case, claim))
                }) else {
                    continue;
                };
                let step = at[g].checked_sub(1).map(|k| &self.system.transitions[k]);
                let mut hypotheses = self.against(case, *g, alive, proving, &lost);
                if step.is_none() && failure.real {
                    hypotheses.extend(ends.iter().map(|t| self.terms.not(*t)));
                }
                let system = self.system;
                let keys = case.focus.get(*g).and_then(Option::as_ref).map_or(&case.keys, |l| &l.keys);
                let (letters, mut asked) = self.letters(step, keys);
                let exactly = self.exactly(*g, claim, step);
                let mut found = None;
                if let Some((exactly, _)) = exactly {
                    let mut with = hypotheses.clone();
                    with.push(self.terms.not(exactly));
                    found = stuck::explain(&mut z3, &mut self.terms, system, names, self.meter, &with, (&case.given, &asked), claim, step)?;
                }
                let unshown = found.is_none() && exactly.as_ref().is_some_and(|e| e.1.is_empty());
                let tried = exactly.filter(|_| found.is_none()).map_or(Vec::new(), |e| e.1);
                if found.is_none() {
                    asked.extend(tried.iter().map(|t| t.2));
                    found = stuck::explain(&mut z3, &mut self.terms, system, names, self.meter, &hypotheses, (&case.given, &asked), claim, step)?;
                }
                failure.stuck = found.map(|(mut stuck, values)| {
                    if let Some((var, ..)) = tried.first() {
                        let member = tried.iter().find(|t| t.0 == *var && values.get(&t.2) == Some(&1));
                        let member = member.map_or_else(String::new, |(_, n, _)| format!(". In the state below `{var}` = {n} would do"));
                        failure.reason = format!("the proof does not find the `{var}` that it asks for{}{member}", self.during(step));
                    }
                    if unshown {
                        failure.reason = format!("{UNFOUND}{}", self.during(step));
                    }
                    let mut contradicted = Vec::new();
                    for (h, goal_h) in self.goals.iter().enumerate() {
                        if !goal_h.lemma {
                            continue;
                        }
                        if let Some(t) = case.known.get(h).and_then(|o| *o) {
                            let mut known: Env = values.iter().map(|(&k, &v)| (k, Value::Word(v))).collect();
                            if self.terms.word(t, &mut known, &mut |_| Value::Word(0)) == 0 {
                                contradicted.push(goal_h.name.to_owned());
                            }
                        }
                    }
                    failure.contradicted_lemmas = contradicted;
                    stuck.whole.extend(self.post(&letters, &values));
                    stuck
                });
                failure.example = failure.stuck.as_ref().map(Stuck::text);
                if let Some(stuck) = failure.stuck.as_ref().filter(|_| failure.real) {
                    failure.values.clone_from(&stuck.values);
                }
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(out.into_iter().collect())
    }

    /// What goal `g`, whose `exists` a proof tries at some members, says where every range is short: `claim`,
    /// or that some other member does. Also those members.
    fn exactly(&mut self, g: usize, claim: T, step: Option<&Transition>) -> Option<(T, Vec<Member>)> {
        let system = self.system;
        let goal = &self.goals[g];
        if quantifiers(system, goal) == 0 {
            return None;
        }
        let (state, before) = step.map_or((&system.init, None), |s| (&s.next, goal.step.then_some(&system.state)));
        let says = self::claim(system, &mut self.terms, (state, before), goal, Reading::Seen, Overflow::Wraps, (&Keys::new(), &[])).ok()?;
        // Nothing shows such a claim to be false.
        let holds = if says.unsettled { self.terms.bool(true) } else { says.holds };
        (says.unshown || says.unsettled || !says.tried.is_empty()).then(|| (self.terms.or(&[claim, holds]), says.tried))
    }

    fn during(&self, step: Option<&Transition>) -> String {
        let Some(step) = step else { return String::new() };
        let set = self.system.state.slots[step.slot].set;
        let at = &self.system.locations[set][step.from];
        format!(" across the step of `{}` at line {} (`{}`)", self.system.world.procs[set].name, at.line, at.text)
    }

    pub(super) fn giveup_hint(&self, step: Option<&Transition>, claim: T) -> String {
        let Some(step) = step else { return String::new() };
        let view = super::facts::view(&self.terms, &self.system.state);
        let mut named: Vec<(String, T)> = view.globals.iter().map(|(k, (t, _))| (k.clone(), *t)).collect();
        for (idx, slot) in view.slots.iter().enumerate() {
            let proc_name = &self.system.world.procs[self.system.state.slots[idx].set].name;
            named.extend(slot.locals.iter().map(|(k, (t, _))| (format!("{proc_name}.{k}"), *t)));
        }
        named.extend(self.system.params.iter().map(|(name, t, _)| (name.clone(), *t)));
        named.retain(|(_, w)| self.terms.is_word(*w) && self.terms.as_bv(*w).is_none());
        let mut hints = String::new();
        if !named.is_empty() {
            let mut roots = step.when.clone();
            roots.push(claim);
            let words: Vec<T> = named.iter().map(|(_, t)| *t).collect();
            let found = self.terms.compared(&roots, &words);
            let mut ranked: Vec<(String, Vec<u64>, usize, usize)> = named
                .into_iter()
                .zip(found)
                .filter(|(_, (eq, bounds, _))| !eq.is_empty() || !bounds.is_empty())
                .filter_map(|((name, _), (eq, bounds, many))| {
                    let vals: Vec<u64> = eq.iter().copied().chain(bounds).collect::<BTreeSet<_>>().into_iter().collect();
                    (1..=16).contains(&vals.len()).then_some((name, vals, eq.len(), many))
                })
                .collect();
            ranked.sort_by(|a, b| b.2.cmp(&a.2).then(b.3.cmp(&a.3)));
            ranked.truncate(4);
            if !ranked.is_empty() {
                let parts: Vec<String> = ranked
                    .into_iter()
                    .map(|(name, vals, _, _)| {
                        let shown = if vals.len() <= 4 {
                            vals.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")
                        } else {
                            format!("{}..={}", vals[0], vals[vals.len() - 1])
                        };
                        format!("`{name}` ({shown})")
                    })
                    .collect();
                hints.push_str(&format!("; deciding words: {}", parts.join(", ")));
            }
        }
        if let Some((label, line, size)) = &step.largest_subterm {
            hints.push_str(&format!("; largest subterm: `{label}` at line {line} ({size} terms)"));
        }
        hints
    }

    /// The messages of the state before the step, by the terms that stand for them.
    fn letters(&mut self, step: Option<&Transition>, keys: &Keys) -> (Vec<Letter>, Vec<T>) {
        let system = self.system;
        let before = if step.is_some() { &system.state } else { &system.init };
        let mail = &system.world.mail;
        let (mut letters, mut asked) = (Vec::new(), Vec::new());
        for k in 0..mail.families.len() {
            for key in keys.get(&group(k)).into_iter().flatten() {
                let sent = self.terms.get(mail.map(before, Seen::Sent, k), key);
                let waiting = self.terms.get(mail.map(before, Seen::Waiting, k), key);
                asked.extend([sent, waiting]);
                asked.extend(key);
                letters.push(Letter { family: k, there: sent, waiting: Some(waiting), key: key.clone() });
            }
        }
        let arrival = step.and_then(|s| s.arrival.as_ref());
        for choice in arrival.iter().flat_map(|a| &a.choices) {
            let here = if let Some((tag, n)) = choice.tag {
                let n = self.terms.bv(8, n);
                self.terms.eq(tag, n)
            } else {
                self.terms.bool(true)
            };
            let there = self.terms.and(&[arrival.unwrap().took, here]);
            asked.push(there);
            asked.extend(&choice.key);
            letters.push(Letter { family: choice.family, there, waiting: None, key: choice.key.clone() });
        }
        (letters, asked)
    }

    /// Each of `letters` that exists where the terms have `values`.
    fn post(&self, letters: &[Letter], values: &BTreeMap<T, u64>) -> Vec<String> {
        let of = |t: &T| values.get(t).copied().unwrap_or(0);
        let mut out = BTreeSet::new();
        for l in letters.iter().filter(|l| of(&l.there) == 1) {
            let key: Vec<String> = l.key.iter().map(|t| of(t).to_string()).collect();
            let what = self.system.world.mail.describe(&self.system.world, l.family, &key);
            out.insert(match l.waiting.as_ref().map(of) {
                None => format!("the step takes {what}"),
                Some(0) => format!("sent {what}, none waits"),
                Some(n) => format!("sent {what}, {n} waiting"),
            });
        }
        out.into_iter().collect()
    }

    /// The state of the model that `z3` holds. What it declares goes with the scope of the question, so
    /// `declared` stays as it is.
    fn example(&self, z3: &mut Solver, declared: &Set) -> Result<Option<String>, Halt> {
        let mut declared = declared.clone();
        let mut asked: Vec<T> = Vec::new();
        stuck::state(&self.terms, self.system, &self.names, &mut |t| {
            asked.push(t);
            Some(0)
        });
        let mut text = String::new();
        for t in &asked {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        z3.send(&text)?;
        if z3.check(self.meter)? != Verdict::Sat {
            return Ok(None);
        }
        let values = z3.values(&asked.iter().map(|t| self.terms.text(*t)).collect::<Vec<_>>())?;
        let known: Map<u64> = asked.into_iter().zip(values.iter().map(|v| number(v).unwrap_or(0))).collect();
        let lines = stuck::state(&self.terms, self.system, &self.names, &mut |t| Some(known.get(&t).copied().unwrap_or(0)));
        Ok(Some(format!("    the state\n        {}", lines.join("\n        "))))
    }

    pub fn open(&mut self, start: &Case, cases: &[Case], alive: &[bool], proving: &[bool]) -> Result<BTreeSet<(u32, Kind)>, Halt> {
        // Where that is more work than is left, only asking one after another tells which places it leaves open.
        if let Some((done, work, notes)) = self.foretold_open.take().filter(|(_, work, _)| *work <= self.meter.left()) {
            notes.into_iter().for_each(|note| self.meter.note(note));
            self.meter.charge(work)?;
            return Ok(done);
        }
        let mut z3 = self.solver()?;
        let all = ahead::risks(self.system, start, cases);
        let mut open = self.told(&all, alive, proving);
        let mut asked_ahead = false;
        for (n, risk) in all.iter().enumerate() {
            open.extend(risk.case.presumed.iter().map(|s| (s.line, s.kind)));
            if risk.sites.is_empty() && risk.case.spilled.is_empty() {
                continue;
            }
            if !asked_ahead && z3.missed() {
                asked_ahead = true;
                self.terms.settle();
                if let Some((done, work, notes)) = self.open_ahead(&all[n..], &open, alive, proving) {
                    notes.into_iter().for_each(|note| self.meter.note(note));
                    self.meter.charge(work)?;
                    self.solvers.lock().unwrap().push(z3);
                    return Ok(done);
                }
            }
            let hypotheses = self.risked(risk, alive, proving);
            for site in risk.all() {
                if open.contains(&(site.line, site.kind)) {
                    continue;
                }
                let safe = self.terms.not(site.when);
                match self.averted(&mut z3, risk, &hypotheses, safe, site.kind) {
                    Ok(Verdict::Unsat) => {}
                    Ok(_) | Err(Halt::Work) => drop(open.insert((site.line, site.kind))),
                    Err(Halt::Failed(why)) if super::solver::died(&why) => drop(open.insert((site.line, site.kind))),
                    Err(halt) => return Err(halt),
                }
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(open)
    }

    /// Runs small instances and discards every guess that a reached state contradicts.
    fn unrefuted(&mut self, pool: &mut Vec<Fact>) -> Result<(), Halt> {
        let system = self.system;
        let now = watched(&mut self.terms, system, &system.state);
        let mut said: BTreeMap<(usize, Seen), Vec<Check>> = BTreeMap::new();
        let mut facts: HashMap<Option<(usize, u64)>, Vec<Check>> = HashMap::new();
        let mut kept = 0;
        let cells: Vec<T> = (0..CELLS).map(|k| self.terms.bv(64, k)).collect();
        pool.retain(|g| {
            let (mut places, mut rest): (Vec<Atom>, Vec<Atom>) = g.any.iter().cloned().partition(|a| matches!(a, Atom::Here(_, _, false)));
            rest.extend(places.drain(LOOKED_UP.min(places.len())..));
            let bare = Fact { any: rest, ..g.clone() };
            let Some(all) = instances(&mut self.terms, system, (&now, &system.state), &bare, &cells, &self.generic) else { return false };
            if all.iter().all(|t| self.terms.as_bool(*t) == Some(true)) {
                return false;
            }
            let picks = choices(system, &g.who);
            let each = all.len() / picks.len().max(1);
            for (n, holds) in all.into_iter().enumerate() {
                let mut at = places.iter().filter_map(|a| if let Atom::Here(role, at, _) = a { Some((picks[n / each][*role], *at)) } else { None });
                let first = at.next();
                match &g.said {
                    Some(s) => said.entry((s.family, s.seen)).or_default().push(Check { guess: kept, also: first, holds }),
                    None => facts.entry(first).or_default().push(Check { guess: kept, also: at.next(), holds }),
                }
            }
            kept += 1;
            true
        });
        let mut keep = vec![true; kept];
        let mut memo = Memo::new(self.terms.len());
        let mut pick = Value::zero;
        for state in self.reached.iter() {
            state.show(&mut memo);
            let places: Vec<u64> = system.state.slots.iter().map(|s| state.get(s.pc).map_or(0, |v| v.word())).collect();
            let mut apply = |checks: Option<&Vec<Check>>| {
                for fact in checks.into_iter().flatten() {
                    let here = fact.also.is_none_or(|(slot, at)| places[slot] == at);
                    if keep[fact.guess] && here && self.terms.word(fact.holds, &mut memo, &mut pick) == 0 {
                        keep[fact.guess] = false;
                    }
                }
            };
            apply(facts.get(&None));
            for (slot, at) in places.iter().enumerate() {
                apply(facts.get(&Some((slot, *at))));
            }
            for ((family, seen), checks) in &said {
                let map = system.world.mail.map(&system.state, *seen, *family);
                let Some(Value::Table(rows, _)) = state.get(map) else { continue };
                for row in rows.keys().take(ENTRIES) {
                    let mark = memo.mark();
                    let key = &self.generic[&group(*family)][0];
                    key.iter().zip(row).for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                    for fact in checks {
                        let here = fact.also.is_none_or(|(slot, at)| places[slot] == at);
                        if keep[fact.guess] && here && self.terms.word(fact.holds, &mut memo, &mut pick) == 0 {
                            keep[fact.guess] = false;
                        }
                    }
                    memo.back(mark);
                }
            }
            self.meter.charge(memo.work())?;
        }
        let mut k = 0;
        pool.retain(|_| {
            k += 1;
            keep[k - 1]
        });
        Ok(())
    }

    fn shown(&self, env: &Env) -> String {
        let mut known = env.clone();
        let lines = stuck::state(&self.terms, self.system, &self.names, &mut |t| {
            let lacks = self.terms.is_constant(t) && !env.contains_key(&t);
            (!lacks).then(|| self.terms.word(t, &mut known, &mut |_| Value::Word(0)))
        });
        format!("    the state\n        {}", lines.join("\n        "))
    }
}
