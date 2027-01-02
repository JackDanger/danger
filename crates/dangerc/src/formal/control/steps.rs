//! The program as a transition system: one location per interleaving point, and one transition
//! for each pair of locations a process can move between in a single coarse step.
//!
//! The locations and their order are those of the model that the explorer runs (`model.rs`).

mod late;
pub mod witness;

use crate::formal::control::vals::Vals;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use self::late::{Effect, Late, Left, Lists};
use self::witness::{Graph, Witnesses};
use super::eval::{Guard, MonitorDef, parse_ty, vague, Eval, Function, Kept, Place as Position, ProcShape, Site, Slot, State, Ty, Val, Variant, World, MISTYPED, UNWRITTEN};
use super::mail::{Arrival, Mail};
use super::saved::written::standing;
use super::sets::{By, Placed, Sets};
use super::syntax::{refuse, Expr, ExprKind, Refusal, Result};
use super::term::{Env, Scalar, Sort, Terms, Value, T};
use crate::ast::{FetchOp, InvariantScope, Op, Place, Program, ReceiveArm, Rhs, RustItem, SharedKind, Stmt, StmtKind, Timeout, Tokens};
use crate::lexer::{render, Token};
use crate::sugar::split_top;

/// Slots for an indexed set of symbolic size: the process that moves and two others, which is
/// every case a predicate over two processes can distinguish.
const REPRESENTATIVES: usize = 3;
const EXPLICIT: u64 = 6;
const PATHS: usize = 4096;
/// How often a step may repeat a loop whose every turn its literals decide.
const REPEATS: usize = 1024;
/// How often it may come to a place in a loop once a branch there depends on the state.
const PATIENCE: usize = 64;

enum Code<'a> {
    Stmt(&'a Stmt),
    Unlock(Guard),
    /// An effect that waits until the step is over, and the effect itself, with how many come after it.
    Defer(usize),
    Perform(usize, usize),
    Start { var: String, from: Tokens, to: Tokens, line: u32 },
    Next { var: String, line: u32 },
    /// Runs the arm that takes the message, in the same step.
    Dispatch { arms: &'a [ReceiveArm], timeout: Option<&'a Timeout>, line: u32 },
    /// Keeps the message and the number of its arm, whose body has interleaving points.
    Pick { id: usize, arms: &'a [ReceiveArm], line: u32 },
    Forget(usize),
}

pub(super) enum Term {
    Open,
    Goto(usize),
    Branch(Tokens, usize, usize),
    Done,
}

enum Head<'a> {
    None,
    Op(&'a Op, Option<String>),
    /// Takes the lock that the last of the location's guards names.
    Lock { until: Option<&'a Tokens> },
    Receive { defers: &'a [Tokens], timeout: bool },
}

pub struct Location<'a> {
    pub line: u32,
    pub text: String,
    head: Head<'a>,
    pub boundary: bool,
    /// Processes would pause here, but none that runs the selected variants gets here.
    pub cut: bool,
    label: Option<String>,
    guards: Vec<Guard>,
    /// The `receive` arms around it, whose patterns bind names here.
    arms: Vec<(usize, &'a ReceiveArm)>,
    code: Vec<Code<'a>>,
    pub(super) term: Term,
    /// At the head of a `for` over literals, the most times that one step can pass it.
    turns: Option<usize>,
    /// How often a step may come here, whatever it has met, before that counts as a loop without an end. One that
    /// starts inside a loop comes to a place there once more than to its head.
    patience: usize,
    /// The `for` loops over literals that this location is inside: each variable and its range.
    within: Vec<(String, i128, i128)>,
    /// The `for` loops with symbolic bounds that this location is inside (when the loop variable is
    /// not mutated or shadowed in the body): each variable, lower-bound tokens, and upper-bound tokens.
    within_for: Vec<(String, Tokens, Tokens)>,
    /// The head of the `for` over literals that this location starts, whose turns start again here.
    restarts: Option<usize>,
    /// The branch of an `if` here that the scenario's held params decide (src/formal/dormant.rs, `decide`).
    decided: Option<bool>,
}

impl Location<'_> {
    /// What a `receive` here leaves for later, and whether it gives up after a time.
    pub fn receive(&self) -> Option<(&[Tokens], bool)> {
        if let Head::Receive { defers, timeout } = &self.head { Some((defers, *timeout)) } else { None }
    }

    /// The shared operation that a process makes by stepping from here.
    pub fn accesses(&self) -> Option<&Op> {
        if let Head::Op(op, _) = &self.head { Some(op) } else { None }
    }

    /// The lock that a process takes by stepping from here.
    pub fn awaits(&self) -> Option<&Guard> {
        self.guards.last().filter(|_| matches!(self.head, Head::Lock { .. }))
    }

    /// The locks that a process has before it steps from here.
    pub fn holds(&self) -> &[Guard] {
        let taken = self.guards.len() - usize::from(matches!(self.head, Head::Lock { .. }));
        &self.guards[..taken]
    }

    pub(super) fn perform_effect(&self) -> Option<usize> {
        self.code.iter().find_map(|c| match c {
            Code::Perform(eff, _) => Some(*eff),
            _ => None,
        })
    }

    pub(super) fn has_defer(&self, eff: usize) -> bool {
        self.code.iter().any(|c| matches!(c, Code::Defer(e) if *e == eff))
    }
}

struct Loop {
    exit: usize,
    again: usize,
    guards: usize,
}

/// Which releases of a lock wait until the step is over.
#[derive(Clone, Copy, Default)]
enum Unlocks {
    #[default]
    None,
    /// Those that the step which took the lock may reach.
    Taken,
    All,
}

#[derive(Default)]
struct Builder<'a> {
    at: Vec<Location<'a>>,
    guards: Vec<Guard>,
    /// Where each of these locks was taken.
    taken: Vec<usize>,
    arms: Vec<(usize, &'a ReceiveArm)>,
    loops: Vec<Loop>,
    late_unlocks: Unlocks,
    late: Late<'a>,
    held: BTreeMap<String, i128>,
}

impl<'a> Builder<'a> {
    fn add(&mut self, line: u32, text: &str, head: Head<'a>, boundary: bool) -> usize {
        self.at.push(Location {
            line,
            text: text.to_owned(),
            head,
            boundary,
            cut: false,
            label: None,
            guards: self.guards.clone(),
            arms: self.arms.clone(),
            code: Vec::new(),
            term: Term::Open,
            turns: None,
            patience: PATIENCE,
            within: Vec::new(),
            within_for: Vec::new(),
            restarts: None,
            decided: None,
        });
        self.at.len() - 1
    }

    fn plain(&mut self, line: u32) -> usize {
        self.add(line, "", Head::None, false)
    }

    fn goto(&mut self, from: usize, to: usize) {
        if matches!(self.at[from].term, Term::Open) {
            self.at[from].term = Term::Goto(to);
        }
    }

    fn step(&mut self, from: usize, s: &Stmt, head: Head<'a>) -> usize {
        let to = self.add(s.line, &s.source, head, true);
        self.goto(from, to);
        to
    }

    fn unlock_beyond(&mut self, at: usize, keep: usize) {
        for k in (keep..self.guards.len()).rev() {
            let guard = self.guards[k].clone();
            self.unlock(at, guard, self.taken[k]);
        }
    }

    fn unlock(&mut self, at: usize, guard: Guard, taken: usize) {
        let late = match self.late_unlocks {
            Unlocks::None => false,
            Unlocks::Taken => self.joins(taken, at),
            Unlocks::All => true,
        };
        if late {
            self.defer(at, Effect::Unlock(guard));
        } else {
            self.at[at].code.push(Code::Unlock(guard));
        }
    }

    /// Whether a step that is at `from` can still be going on at `to`, which code further on may not change.
    fn joins(&self, from: usize, to: usize) -> bool {
        let (mut seen, mut left) = (BTreeSet::from([from]), vec![from]);
        while let Some(at) = left.pop() {
            if at == to {
                return true;
            }
            let next = match self.at[at].term {
                Term::Goto(to) => vec![to],
                Term::Branch(_, then, otherwise) => vec![then, otherwise],
                Term::Open | Term::Done => Vec::new(),
            };
            left.extend(next.into_iter().filter(|k| !self.at[*k].boundary && seen.insert(*k)));
        }
        false
    }

    fn defer(&mut self, at: usize, effect: Effect<'a>) {
        self.at[at].code.push(Code::Defer(self.late.sites.len()));
        self.late.sites.push(effect);
    }

    fn lower(&mut self, stmts: &'a [Stmt], mut cur: usize) -> Result<usize> {
        let mut stmts = stmts.iter().peekable();
        let mut last_init: Option<(String, i128)> = None;
        while let Some(s) = stmts.next() {
            let init_now = parse_init_stmt(s);
            if !(s.is_interleaving_point() || s.needs_lowering()) {
                self.at[cur].code.push(Code::Stmt(s));
                last_init = init_now;
                continue;
            }
            let prev_init = std::mem::take(&mut last_init);
            match &s.kind {
                StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => {
                    cur = self.step(cur, s, Head::Op(op, Some(name.clone())));
                }
                StmtKind::OpStmt(op) => cur = self.step(cur, s, Head::Op(op, None)),
                StmtKind::Pause => cur = self.step(cur, s, Head::None),
                StmtKind::Label(name) => {
                    cur = self.step(cur, s, Head::None);
                    self.at[cur].label = Some(name.clone());
                }
                StmtKind::Lock { guard, lock, index, until, body } => {
                    let guard = Guard { name: guard.clone(), lock: lock.clone(), at: index.as_ref().map(|i| render(i)) };
                    self.guards.push(guard.clone());
                    let acquired = self.step(cur, s, Head::Lock { until: until.as_ref() });
                    self.taken.push(acquired);
                    let last = self.lower(body, acquired)?;
                    self.guards.pop();
                    self.taken.pop();
                    self.unlock(last, guard, acquired);
                    cur = last;
                }
                StmtKind::If { cond, then, otherwise } => {
                    if cond.first().is_some_and(|t| t.is("let")) {
                        return refuse(s.line, "`if let`");
                    }
                    let (t, e, join) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.at[cur].term = Term::Branch(cond.clone(), t, e);
                    self.at[cur].decided = crate::formal::dormant::decide(cond, &self.held);
                    let end = self.lower(then, t)?;
                    self.goto(end, join);
                    let end = self.lower(otherwise.as_deref().unwrap_or(&[]), e)?;
                    self.goto(end, join);
                    cur = join;
                }
                StmtKind::While { cond, body } => {
                    let starts = cur;
                    let (head, inside, exit) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.at[head].term = Term::Branch(cond.clone(), inside, exit);
                    self.loops.push(Loop { exit, again: head, guards: self.guards.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, head);
                    if let Some((var, lo, hi)) = bounded_loop(prev_init.as_ref(), Some(cond), body) {
                        let most = usize::try_from(hi - lo).ok().map(|n| n + 1);
                        self.at[head].turns = most;
                        self.at[starts].restarts = Some(head);
                        for k in (head..self.at.len()).filter(|k| *k != exit && *k != head) {
                            self.at[k].patience = self.at[k].patience.max(most.map_or(0, |n| n + 1));
                            self.at[k].within.push((var.clone(), lo, hi));
                        }
                    }
                    cur = exit;
                }
                StmtKind::Loop { body } => {
                    let starts = cur;
                    let (head, exit) = (self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.loops.push(Loop { exit, again: head, guards: self.guards.len() });
                    let end = self.lower(body, head)?;
                    self.loops.pop();
                    self.goto(end, head);
                    if let Some((var, lo, hi)) = bounded_loop(prev_init.as_ref(), None, body) {
                        let most = usize::try_from(hi - lo).ok().map(|n| n + 1);
                        self.at[head].turns = most;
                        self.at[starts].restarts = Some(head);
                        for k in (head..self.at.len()).filter(|k| *k != exit && *k != head) {
                            self.at[k].patience = self.at[k].patience.max(most.map_or(0, |n| n + 1));
                            self.at[k].within.push((var.clone(), lo, hi));
                        }
                    }
                    cur = exit;
                }
                StmtKind::For { var, iter, body } => {
                    let ends = split_top(iter, "..");
                    let [from, to] = ends.as_slice() else { return refuse(s.line, "this `for` range") };
                    let var = crate::sema::for_var(var, s.line);
                    let start = Code::Start { var: var.clone(), from: from.clone(), to: to.clone(), line: s.line };
                    self.at[cur].code.push(start);
                    let starts = cur;
                    let (head, inside) = (self.plain(s.line), self.plain(s.line));
                    let (step, exit) = (self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    let cond = crate::sugar::toks(&format!("{var} < __end_{var}"), s.line);
                    self.at[head].term = Term::Branch(cond, inside, exit);
                    self.at[step].code.push(Code::Next { var: var.clone(), line: s.line });
                    self.at[step].term = Term::Goto(head);
                    self.loops.push(Loop { exit, again: step, guards: self.guards.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, step);
                    // Over literals, the variable stays in its range wherever the loop pauses, and no
                    // step passes the head more often than the loop has turns.
                    if let (Some(lo), Some(hi)) = (literal_int(from), literal_int(to)) {
                        if lo <= hi {
                            self.at[head].turns = usize::try_from(hi - lo).ok().map(|n| n + 1);
                            self.at[starts].restarts = Some(head);
                            for k in (head..self.at.len()).filter(|k| *k != exit && *k != head) {
                                self.at[k].within.push((var.clone(), lo, hi));
                            }
                        }
                    } else if !mutates_or_shadows(body, &var) {
                        for k in (head..self.at.len()).filter(|k| *k != exit && *k != head) {
                            self.at[k].within_for.push((var.clone(), from.clone(), to.clone()));
                        }
                    }
                    cur = exit;
                }
                StmtKind::Block(body) => cur = self.lower(body, cur)?,
                StmtKind::Send { .. } => self.defer(cur, Effect::Send(s)),
                StmtKind::Break | StmtKind::Continue => {
                    let Some(target) = self.loops.last() else { return refuse(s.line, "`break` outside a loop") };
                    let to = if matches!(s.kind, StmtKind::Break) { target.exit } else { target.again };
                    let keep = target.guards;
                    if matches!(self.at[cur].term, Term::Open) {
                        self.unlock_beyond(cur, keep);
                    }
                    if let Some(pause) = stmts.next_if(|s| matches!(s.kind, StmtKind::Pause)) {
                        cur = self.step(cur, pause, Head::None);
                        self.at[cur].guards.truncate(keep);
                    }
                    self.goto(cur, to);
                    cur = self.plain(s.line);
                }
                StmtKind::Return => {
                    if matches!(self.at[cur].term, Term::Open) {
                        self.unlock_beyond(cur, 0);
                        self.at[cur].term = Term::Done;
                    }
                    cur = self.plain(s.line);
                }
                StmtKind::Receive { id, arms, defers, timeout } => {
                    cur = self.step(cur, s, Head::Receive { defers, timeout: timeout.is_some() });
                    if !s.receive_needs_arm_lowering() {
                        self.at[cur].code.push(Code::Dispatch { arms, timeout: timeout.as_ref(), line: s.line });
                        continue;
                    }
                    self.at[cur].code.push(Code::Pick { id: *id, arms, line: s.line });
                    let join = self.plain(s.line);
                    let mut test = cur;
                    for (k, a) in arms.iter().enumerate() {
                        self.arms.push((*id, a));
                        let body = self.plain(a.body.first().map_or(s.line, |b| b.line));
                        let end = self.lower(&a.body, body)?;
                        self.arms.pop();
                        let next = self.plain(s.line);
                        self.at[test].term = Term::Branch(crate::sugar::toks(&format!("__dg_arm_{id} == {k}"), s.line), body, next);
                        self.at[end].code.push(Code::Forget(*id));
                        self.goto(end, join);
                        test = next;
                    }
                    if let Some(t) = timeout {
                        test = self.lower(&t.body, test)?;
                    }
                    self.goto(test, join);
                    cur = join;
                }
                _ => return refuse(s.line, format!("an interleaving point inside `{}`", s.source)),
            }
        }
        Ok(cur)
    }
}

pub struct Transition {
    pub slot: usize,
    pub from: usize,
    /// What the step assumes: where the process is, the branches it takes, the values it draws.
    pub when: Vec<T>,
    pub room: Vec<T>,
    /// The same without what follows only if the `#[invariant]` of each loop holds, where the step has such a loop.
    /// Whether they hold is asked with this.
    pub bare: Option<Vec<T>>,
    pub next: State,
    pub arrival: Option<Arrival>,
    pub sites: Vec<Site>,
    /// The step reads a value that stands for any of several.
    pub drawn: bool,
    pub tallied: witness::Tallied,
    /// Fresh terms produced by `choose(...)` during this transition, in evaluation order.
    pub choices: Vec<T>,
    /// The `danger_rt::quiet()` that the step reads, each true only where nothing else can step.
    pub quiet: Vec<T>,
    /// Largest term-count delta recorded for a call or loop during this transition.
    pub largest_subterm: Option<(String, u32, usize)>,
}

/// A process about to step from a location: whether it can, and what may go wrong when it does.
pub struct Stop {
    pub slot: usize,
    pub from: usize,
    /// The process exists and is here.
    pub here: Vec<T>,
    /// Whether it can step. A wait on a value that is not tracked counts as one that may last.
    pub enabled: T,
    /// Waiting on a weak-atomic `load .. until` whose value is not tracked.
    pub waits_unseen: bool,
    /// Whether it waits for a mutex that someone holds, which even a `daemon` may not do forever.
    pub locked: T,
    /// Constraints on the values the step draws.
    pub facts: Vec<T>,
    pub sites: Vec<Site>,
    pub drawn: bool,
}

pub struct System<'a> {
    pub world: World,
    pub locations: Vec<Vec<Location<'a>>>,
    pub state: State,
    /// What holds of `state` by construction: slots of a set are distinct members in its range.
    pub shape: Vec<T>,
    pub init: State,
    pub starts: Vec<T>,
    pub start_sites: Vec<Site>,
    /// The start reads a value that stands for any of several.
    pub start_drawn: bool,
    pub transitions: Vec<Transition>,
    /// Steps of the other representatives, which the simulation takes and the proof covers by symmetry.
    pub mirrored: Vec<Transition>,
    /// Every location of every slot, whether or not some step leaves it.
    pub stops: Vec<Stop>,
    pub witnesses: Witnesses,
    /// The locations that the selected variants leave reachable, and where each leads.
    pub graphs: Vec<Graph>,
    /// The sets whose processes may wait forever.
    pub daemons: Vec<bool>,
    /// The sets whose processes move at last if they stay able to.
    pub fair: Vec<bool>,
    pub idle: Vec<bool>,
    pub params: Vec<(String, T, Option<u64>)>,
    /// The values of the params held at the model's.
    pub pinned: Vec<T>,
    /// The params that the program adds or subtracts.
    pub offsets: Vec<T>,
    /// Shared words that only `fetch +=` and `fetch -=` change, by explicit processes.
    pub tallied: Vec<String>,
    /// The locals of each set that some statement uses together with shared or aux state.
    pub linked: Vec<BTreeSet<String>>,
    /// The locals of each set that count up.
    pub stepped: Vec<BTreeSet<String>>,
    /// Orderings checked by `ensures` clauses between `__old_<var>` and `<var>` per process set.
    pub ensured_olds: Vec<BTreeMap<(String, String), Vec<super::facts::Order>>>,
    pub assumed: Vec<String>,
    /// The names that processes give their own index.
    pub indexes: Vec<String>,
    /// Limits on the params that the model's values meet.
    pub bounds: Vec<String>,
    /// How many of `shape` are the model's constraints on its params.
    pub stated: usize,
    /// The limit of a promise whose steps are counted, if it is a number.
    pub limit: Option<u64>,
    /// The trigger and answer predicates of an unbounded promise, evaluated on `state`.
    pub promise_asks: Option<T>,
    pub promise_answers: Option<T>,
    /// The measure that a promise gives with `decreases`, evaluated on `state`: unsigned words, the first the most significant.
    pub promise_measure: Vec<T>,
    /// Predicates that only the explorer judges, but whose evaluation must not fail either.
    pub watched: Vec<(String, Tokens)>,
    /// Declarations that only the explorer evaluates.
    pub unread: Vec<String>,
    pub(super) types: Vec<BTreeMap<String, Ty>>,
}

impl System<'_> {
    /// Whether a proof knows some of the state only at the messages or members that a step names.
    pub fn partial(&self) -> bool {
        fn listed(v: &Val) -> bool {
            match v {
                Val::Set { .. } => true,
                Val::Struct(_, fields) => fields.values().any(listed),
                Val::Array(parts) | Val::Tuple(parts) | Val::Enum { cases: parts, .. } => parts.iter().any(listed),
                Val::Option { inner, .. } => listed(inner),
                Val::Result { good, bad, .. } => listed(good) || listed(bad),
                _ => false,
            }
        }
        let set = |state: &State| state.globals.values().chain(state.slots.iter().flat_map(|s| s.locals.values())).any(listed);
        !self.world.mail.families.is_empty() || !self.world.sets.derived.is_empty() || set(&self.state) || set(&self.init)
    }
}

pub fn tally(name: &str) -> String {
    format!("__added_{name}")
}

/// The word that counts the steps since the oldest request without an answer, from one. It is zero
/// while nothing waits.
pub const LATE: &str = "__late";

pub struct Setup<'a> {
    pub program: &'a Program,
    pub selected: &'a [String],
    /// Leave out the model's constraints on its params.
    pub unlimited: bool,
    /// Params fixed at the model's value instead of standing for every value of their type.
    pub pinned: &'a [String],
    pub offsets: &'a [String],
    /// Track who holds, wrote or took each word that some process waits on, and count processes.
    pub witnesses: bool,
    /// Claims and facts whose counts of processes the steps are to keep.
    pub asked: &'a [&'a [Token]],
    /// Assume at most this many processes in each set of symbolic size.
    pub most: Option<u64>,
    /// The promise whose steps to count.
    pub promise: Option<&'a super::response::Promise>,
    /// Saved or suggested facts, which may count messages in ways that no claim does.
    pub facts: Vec<&'a Tokens>,
    /// Keep the order of messages from one sender.
    pub ordered: bool,
}

fn at<X>(line: u32) -> impl FnOnce(crate::diag::Error) -> Result<X> {
    move |e| refuse(line, e.to_string())
}

pub fn build<'a>(setup: &Setup<'a>, terms: &mut Terms) -> Result<System<'a>> {
    build_mode(setup, terms, false)
}

pub fn build_sc<'a>(setup: &Setup<'a>, terms: &mut Terms) -> Result<System<'a>> {
    build_mode(setup, terms, true)
}

fn build_mode<'a>(setup: &Setup<'a>, terms: &mut Terms, sc: bool) -> Result<System<'a>> {
    crate::slice::record_ran();
    if !setup.program.fine && !setup.program.fair {
        return Ok(assemble(setup, terms, None, true, sc)?.0);
    }
    let (_, lates) = assemble(setup, &mut Terms::default(), None, true, sc)?;
    let lists: Vec<Lists> = lates.into_iter().map(|late| late.found.map(RefCell::into_inner).unwrap_or_default()).collect();
    Ok(assemble(setup, terms, Some(&lists), true, sc)?.0)
}

/// What a claim may read, without the steps, which take nearly all the time of [`build`].
pub fn still<'a>(setup: &Setup<'a>, terms: &mut Terms) -> Result<System<'a>> {
    Ok(assemble(setup, terms, None, false, false)?.0)
}

/// Without `lists`, a program whose steps leave effects behind stands for no run yet: they only show which
/// lists these are.
fn assemble<'a>(setup: &Setup<'a>, terms: &mut Terms, lists: Option<&[Lists]>, steps: bool, sc: bool) -> Result<(System<'a>, Vec<Late<'a>>)> {
    let program = setup.program;
    if program.unwinds {
        return refuse(1, "`#![panic(unwind)]`: a caught panic");
    }
    if let Some(p) = program.procs.iter().find(|p| p.mailbox.is_some() && !program.placed) {
        return refuse(p.line, "a mailbox in a program whose steps are not decided yet");
    }
    if let Some((name, _)) = program.invariant_scopes.iter().find(|(_, s)| *s == InvariantScope::Assumed) {
        return refuse(1, format!("the assumed invariant `{name}`"));
    }
    if let Some(s) = program.shared.iter().find(|s| s.havoc && matches!(s.kind, SharedKind::Mutex { .. })) {
        return refuse(s.line, format!("the havoc mutex `{}`", s.name));
    }
    if let Some(c) = program.contracts.first() {
        return refuse(c.line, format!("the contract `{}`", c.name));
    }
    let (symbols, infos) = crate::sema::analyze(program).or_else(at(0))?;
    let live = selected(program, setup.selected);
    let weak = if sc {
        std::collections::BTreeSet::new()
    } else {
        crate::sema::analyze(&live).map_or(symbols.weak, |(symbols, _)| symbols.weak)
    };
    let mut world = World { weak: weak.iter().chain(&symbols.havoc).cloned().collect(), ..World::default() };
    world.auxes = program.auxes.iter().map(|a| a.name.clone()).collect();
    mark_weak(program, &mut world);
    let collected = items(program, &mut world);
    let (mut constraints, mut opening) = (Vec::new(), Vec::new());
    let params = constants(setup, &collected, &mut world, terms, &mut constraints, &mut opening)?;
    let (mut shape, mut assumed, mut bounds) = (Vec::new(), Vec::new(), Vec::new());
    for (holds, text) in constraints {
        shape.push(holds);
        if met(terms, &params, holds) { &mut bounds } else { &mut assumed }.push(text);
    }
    let stated = shape.len();
    if let Some(promise) = setup.promise.filter(|p| !p.mine.is_empty()) {
        let me = terms.fresh(super::response::ME, Sort::Scalar(Scalar::Bv(64)));
        world.constants.insert(super::response::ME.to_owned(), Val::Int { signed: false, t: me });
        world.me = Some((me, promise.mine.clone()));
    }

    let (mut locations, mut lates) = (Vec::new(), Vec::new());
    let held = crate::formal::dormant::held_values(program);
    for proc in &program.procs {
        if proc.dormant {
            return refuse(proc.line, format!("the dormant process `{}`: the prover follows a `start` of a single process, run once, only in a single process that is not dormant, under `if`s on params and literals, in no loop", proc.name));
        }
        if proc.may_panic {
            return refuse(proc.line, format!("`#[may_panic]` on `{}`", proc.name));
        }
        let late_unlocks = match program {
            Program { fine: true, .. } => Unlocks::All,
            // An idle proc moves only when the rest wait, which the prover does not follow: it
            // proves for any schedule of it, as for an unfair one.
            Program { fair: true, .. } if proc.unfair || program.idle.contains(&proc.name) => Unlocks::All,
            Program { fair: true, .. } => Unlocks::Taken,
            _ => Unlocks::None,
        };
        let mut b = Builder { late_unlocks, held: held.clone(), ..Builder::default() };
        let entry = b.add(proc.line, "start", Head::None, true);
        let end = b.lower(&proc.body, entry)?;
        if matches!(b.at[end].term, Term::Open) {
            b.at[end].term = Term::Done;
        }
        match lists {
            Some(lists) => late::place(&mut b.late, &mut b.at, &lists[locations.len()], proc.line)?,
            None => b.late.found = Some(RefCell::default()),
        }
        let mut labels: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for (k, l) in b.at.iter().enumerate() {
            if let Some(label) = &l.label {
                labels.entry(label.clone()).or_default().push(k as u64);
            }
        }
        let (lo, hi) = {
            let mut e = Eval::new(&world, terms, State::default());
            match &proc.index {
                Some((_, lo, hi)) => {
                    let (lo, hi) = (e.tokens(lo, proc.line)?, e.tokens(hi, proc.line)?);
                    let ends = (e.int(lo, 64, proc.line)?, e.int(hi, 64, proc.line)?);
                    opening.append(&mut e.sites);
                    ends
                }
                None => (e.terms.bv(64, 0), e.terms.bv(64, 1)),
            }
        };
        let places = positions(&b.at, &labels);
        // Where the process holds each lock, and where it waits out the ticks of a `blocking for D`
        // call (the host's `__hb_E` wait, src/parser/host.rs): what the holder forms read.
        let mut holding: BTreeMap<String, Vec<(u64, Option<String>)>> = BTreeMap::new();
        let mut inside: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for (k, l) in b.at.iter().enumerate() {
            for g in l.holds() {
                holding.entry(g.lock.clone()).or_default().push((k as u64, g.at.clone()));
            }
            if let Some(effect) = l.awaits().and_then(|g| g.name.strip_prefix("__hb_")) {
                inside.entry(effect.to_owned()).or_default().push(k as u64);
            }
        }
        let count = terms.as_bv(lo).zip(terms.as_bv(hi)).map(|(lo, hi)| hi.saturating_sub(lo));
        world.procs.push(ProcShape {
            name: proc.name.clone(),
            symbolic: count.is_none_or(|n| n > EXPLICIT),
            lo,
            hi,
            places,
            domain: proc.index.as_ref().map(|(_, lo, hi)| format!("{}..{}", crate::lexer::pretty(lo), crate::lexer::pretty(hi))),
            labels: labels.into_iter().map(|(name, at)| (name, at.iter().flat_map(|k| b.late.before(*k).chain([*k])).collect())).collect(),
            done: b.at.len() as u64,
            holding,
            inside,
            gate: None,
            after: after_labels(&b.at, &b.late),
        });
        locations.push(b.at);
        lates.push(b.late);
    }
    for (started, starter) in &program.gated {
        let (Some(p), Some(k)) = (program.procs.iter().position(|p| p.name == *started), program.procs.iter().position(|p| p.name == *starter)) else { continue };
        let site = crate::formal::dormant::site(started);
        let marks: Vec<usize> = locations[k].iter().enumerate().filter(|(_, l)| l.code.iter().any(|c| matches!(c, Code::Stmt(s) if crate::formal::dormant::runs(s, &site)))).map(|(n, _)| n).collect();
        if marks.len() != 1 {
            return refuse(program.procs[k].line, format!("`start {started}`, which is no one step of `{starter}`"));
        }
        world.procs[p].gate = Some((k, past(&locations[k], &lates[k], &marks)));
    }
    if let Some(most) = setup.most {
        for (proc, set) in program.procs.iter().zip(&world.procs).filter(|(_, set)| set.symbolic) {
            let (count, limit) = (terms.bin("bvsub", set.hi, set.lo), terms.bv(64, most));
            let few = terms.cmp("bvule", count, limit);
            let few = unless(terms, few, &opening);
            let Some((_, lo, hi)) = &proc.index else { continue };
            let count = if terms.as_bv(set.lo) == Some(0) { render(hi) } else { format!("({}) - ({})", render(hi), render(lo)) };
            if terms.as_bool(few) != Some(true) {
                shape.push(few);
                let list = if met(terms, &params, few) { &mut bounds } else { &mut assumed };
                list.push(format!("{count} <= {most}"));
            }
        }
    }
    let mut pinned = Vec::new();
    for p in &program.params {
        if let (true, Some(Val::Int { t, .. })) = (setup.pinned.contains(&p.name), world.constants.get(&p.name)) {
            pinned.push(*t);
        }
    }
    let mut offsets = Vec::new();
    for name in setup.offsets {
        if let Some(Val::Int { t, .. }) = world.constants.get(name) {
            offsets.push(*t);
        }
    }
    let typed = |(k, info): (usize, &crate::sema::ProcInfo)| {
        let message = program.procs[k].mailbox.as_ref().map(|m| parse_ty(&render(&m.message)));
        let received = |name: &str| name.starts_with(super::mail::KEPT).then(|| message.clone()).flatten();
        let ty = |h: &crate::sema::Hoisted| match received(&h.name) {
            Some(message) => Ty::Option(Box::new(Ty::Tuple(vec![Ty::Pid, message]))),
            None => parse_ty(&h.ty),
        };
        info.hoisted.iter().map(|h| (h.name.clone(), ty(h))).collect()
    };
    let mut types: Vec<BTreeMap<String, Ty>> = infos.iter().enumerate().map(typed).collect();
    let liveness = setup.promise.is_some_and(|p| p.limit.is_none());
    world.mail = Mail::of(&live, &world, &setup.facts, setup.ordered, liveness)?;
    world.sets = Sets::of(&live, &world, terms);
    let mut linked = linked(program);
    for ((late, types), linked) in lates.iter().zip(&mut types).zip(&mut linked) {
        let kept = late.locals(program, &world)?;
        linked.extend(kept.keys().cloned());
        types.extend(kept);
    }

    let mut writers: BTreeMap<String, (bool, bool)> = BTreeMap::new();
    for (k, proc) in live.procs.iter().enumerate() {
        crate::ast::walk(&proc.body, &mut |s| {
            if let Some(op) = s.op() {
                let Some(place) = op.place() else { return };
                let entry = writers.entry(place.name.clone()).or_insert((true, true));
                if !matches!(op, Op::Load { .. } | Op::Fetch { kind: FetchOp::Add | FetchOp::Sub, .. })
                    && !(liveness && witness::cas_inc_local(op).is_some())
                {
                    entry.0 = false;
                }
                if world.procs[k].symbolic && !matches!(op, Op::Load { .. }) {
                    entry.1 = false;
                }
            }
        });
    }
    let tallied: Vec<String> = program
        .shared
        .iter()
        .filter(|s| matches!(&s.kind, SharedKind::Atomic { prim } if prim != "bool") && !world.weak.contains(&s.name))
        .filter(|s| writers.get(&s.name) == Some(&(true, true)))
        .map(|s| s.name.clone())
        .collect();

    let (mut init, start_sites, start_drawn) = initial(program, &world, terms, &types, &tallied, &mut shape, setup.witnesses)?;
    for name in &tallied {
        if let Val::Int { t, .. } = init.globals[name] {
            world.tallied.insert(name.clone(), t);
        }
    }
    let graphs: Vec<Graph> = locations.iter().zip(&lates).map(|(all, late)| witness::graph(&world, terms, all, late)).collect();
    let mut witnesses = if setup.witnesses { Witnesses::plan(program, &world, &locations, &graphs, &init, terms, setup.promise.is_some_and(|p| p.limit.is_none())) } else { Witnesses::default() };
    // The graph lacks the places after a deferred effect until the lists of these are known.
    if !(program.fine || program.fair) || lists.is_some() {
        for (all, graph) in locations.iter_mut().zip(&graphs) {
            for (at, location) in all.iter_mut().enumerate().filter(|(at, l)| l.boundary && !graph.contains_key(&(*at as u64))) {
                debug_assert!(at > 0, "every process starts at its first place");
                (location.boundary, location.cut) = (false, true);
            }
        }
    }
    if setup.asked.iter().any(|t| t.iter().any(|t| t.is("count"))) {
        let any = arbitrary(program, &world, terms, &types, &tallied, &[], &init)?;
        let other = arbitrary(program, &world, terms, &types, &tallied, &[], &init)?;
        let places: Vec<Vec<u64>> = locations
            .iter()
            .map(|all| all.iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64).chain([all.len() as u64]).collect())
            .collect();
        let (kept, refused) = super::sets::placed(&world, terms, [&any, &other], &init, &places, setup.asked);
        world.uncounted = refused;
        for Placed { set, key: filter, by } in kept {
            let shape = &world.procs[set];
            let domain = shape.domain.as_deref().unwrap_or("0..1");
            let within = match by {
                By::Place(within) => within,
                By::State(passes, text) => {
                    let word = witnesses.pass(set, passes);
                    world.counted.push(Kept { set, filter, word, text: format!("(({domain}).filter({text}).count() as u64)") });
                    continue;
                }
            };
            let away: BTreeSet<u64> = places[set].iter().copied().filter(|at| !within.contains(at)).collect();
            let (few, not) = if away.len() < within.len() { (&away, "!") } else { (&within, "") };
            let there: Vec<String> = few.iter().map(|at| standing(shape, &format!("{}[*i]", shape.name), *at)).collect();
            let there = if there.len() == 1 { there.concat() } else { format!("({})", there.join(" || ")) };
            let text = format!("(({}).filter(|i| {not}{there}).count() as u64)", domain);
            let word = witnesses.keep(set, within);
            world.counted.push(Kept { set, filter, word, text });
        }
    }
    witnesses.begin(&world, terms, &mut init);
    witnesses.assemble(&world, terms, &mut init)?;
    let mut limit = None;
    if let Some(promise) = setup.promise {
        let other = [
            promise.limit.is_some() && !world.weak.is_empty(),
            !program.recoveries.is_empty(),
            promise.limit.is_some() && program.procs.iter().any(|p| p.mailbox.is_some()),
        ];
        if other.contains(&true) {
            return refuse(promise.line, "a promise, except between processes that share memory in one order");
        }
        if promise.limit.is_some() && (!program.fine || world.procs.iter().any(|p| p.symbolic)) {
            return refuse(promise.line, "a bound on steps, except between single processes and sets of a fixed size");
        }
        limit = promise.limit(&world, terms, &init)?;
        let late = promise.late(&world, terms, &init, None, false)?;
        init.globals.insert(LATE.to_owned(), Val::Int { signed: false, t: late });
    }
    let state = arbitrary(program, &world, terms, &types, &tallied, &witnesses.quotas, &init)?;
    let (mut promise_asks, mut promise_answers, mut promise_measure) = (None, None, Vec::new());
    if let Some(promise) = setup.promise {
        promise_answers = Some(promise.holds(&world, terms, &state, &promise.answers)?);
        if let Some(asks) = &promise.asks {
            promise_asks = Some(promise.holds(&world, terms, &state, asks)?);
        }
        for measure in &promise.measure {
            promise_measure.push(promise.counts(&world, terms, &state, measure)?);
        }
    }
    shape.extend(witnesses.counted(&world, terms, &state));
    for slot in &state.slots {
        let boundary = locations[slot.set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
        let mut real = Vec::new();
        for at in boundary.chain([world.procs[slot.set].done]) {
            let at = terms.bv(16, at);
            real.push(terms.eq(slot.pc, at));
        }
        shape.push(terms.or(&real));
    }
    // A spec's lock is free wherever the prover looks: each action takes it and lets it go in one step
    // (src/spec_proof.rs). Without this a stuck state may have everyone waiting for a lock that nobody holds. Only for a
    // lowered spec, and only with coarse steps (`fine` and `fair` put a release in a later step of its own): in other
    // programs the fact changed which proofs the prover found (host_fixed.dg, 2027-01-02).
    if super::saved::SPEC.get().is_some() && !(program.fine || program.fair) {
        let mut locks: BTreeSet<&str> = BTreeSet::new();
        let mut paused: BTreeSet<&str> = BTreeSet::new();
        for location in locations.iter().flatten() {
            locks.extend(location.guards.iter().map(|g| g.lock.as_str()));
            if location.boundary || location.cut {
                paused.extend(location.holds().iter().map(|g| g.lock.as_str()));
            }
        }
        for lock in locks.difference(&paused) {
            match Locks::of(&state, lock) {
                Some(Locks::One(t)) => shape.push(terms.not(t)),
                Some(Locks::Each(each)) => shape.extend(each.iter().map(|t| terms.not(*t))),
                _ => {}
            }
        }
    }
    // Where a process pauses inside a `for` over literals, its variable is in the loop's range.
    for slot in &state.slots {
        for (at, location) in locations[slot.set].iter().enumerate().filter(|(_, l)| l.boundary && !l.within.is_empty()) {
            let at = terms.bv(16, at as u64);
            let here = terms.eq(slot.pc, at);
            for (var, lo, hi) in &location.within {
                let Some(Val::Int { signed, t }) = slot.locals.get(var) else { continue };
                let width = terms.width(*t);
                if lo >= hi || ![*lo, *hi - 1].into_iter().all(|n| holds_literal(width, *signed, n)) {
                    continue;
                }
                let (lo, last, hi) = (terms.bv(width, *lo as u64), terms.bv(width, (*hi - 1) as u64), holds_literal(width, *signed, *hi).then(|| terms.bv(width, *hi as u64)));
                let le = if *signed { "bvsle" } else { "bvule" };
                let above = terms.cmp(le, lo, *t);
                let below = terms.cmp(le, *t, last);
                let ends = match slot.locals.get(&format!("__end_{var}")) {
                    Some(Val::Int { t: end, .. }) if terms.width(*end) == width && hi.is_some() => terms.eq(*end, hi.unwrap_or(last)),
                    _ => terms.bool(true),
                };
                let inside = terms.and(&[above, below, ends]);
                let fact = terms.implies(here, inside);
                shape.push(fact);
            }
        }
    }
    for (slot_idx, slot) in state.slots.iter().enumerate() {
        for (at, location) in locations[slot.set].iter().enumerate().filter(|(_, l)| l.boundary && !l.within_for.is_empty()) {
            let at = terms.bv(16, at as u64);
            let here = terms.eq(slot.pc, at);
            let mut pure_slots: Vec<super::eval::Slot> = state
                .slots
                .iter()
                .map(|s| super::eval::Slot { locals: super::vals::Vals::new(), ..s.clone() })
                .collect();
            if let Some((idx_var, _, _)) = &program.procs[slot.set].index {
                pure_slots[slot_idx].locals.insert(idx_var.clone(), Val::Int { signed: false, t: slot.index });
            }
            let init_slot = State { globals: super::vals::Vals::new(), slots: pure_slots };
            for (var, from_toks, to_toks) in &location.within_for {
                let Some(Val::Int { signed, t }) = slot.locals.get(var) else { continue };
                let Some(Val::Int { signed: end_signed, t: end }) = slot.locals.get(&format!("__end_{var}")) else { continue };
                let width = terms.width(*t);
                if *signed != *end_signed || terms.width(*end) != width {
                    continue;
                }
                let (lt, le) = if *signed { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
                let mut parts = vec![terms.cmp(lt, *t, *end)];
                let ty = Ty::Int(width, *signed);
                let line = location.line;
                let eval_pure = |terms: &mut Terms, toks: &[Token]| {
                    let mut e = Eval::new(&world, terms, init_slot.clone());
                    e.me = Some(slot_idx);
                    match e.typed_tokens(toks, &ty, line) {
                        Ok(Val::Int { t: v, .. }) if e.sites.is_empty() && !e.drawn => Some(v),
                        _ => None,
                    }
                };
                if let Some(lo) = eval_pure(terms, from_toks) {
                    parts.push(terms.cmp(le, lo, *t));
                }
                if let Some(hi) = eval_pure(terms, to_toks) {
                    parts.push(terms.eq(*end, hi));
                }
                let inside = terms.and(&parts);
                shape.push(terms.implies(here, inside));
            }
        }
    }
    // A started process stands at its first place until its starter has run the `start`: the places it
    // has then are closed under its steps, so this holds in every state that a run reaches.
    for slot in &state.slots {
        let Some((starter, places)) = &world.procs[slot.set].gate else { continue };
        let Some(other) = state.slots.iter().find(|s| s.set == *starter) else { continue };
        let first = terms.bv(16, 0);
        let waits = terms.eq(slot.pc, first);
        let mut parts = vec![waits];
        for n in places {
            let n = terms.bv(16, *n);
            parts.push(terms.eq(other.pc, n));
        }
        shape.push(terms.or(&parts));
    }
    // A local that every path to a place last set to a literal holds that literal there (a cell transition's
    // `__n_phase = 2;` before its `store`, `let mut id = mutation;` after `let mutation = 2;`), whatever the search
    // picks for it.
    let mut known_literals: BTreeMap<usize, Vec<BTreeMap<Literal, Vec<u64>>>> = BTreeMap::new();
    for slot in &state.slots {
        let tracked: Vec<(String, Val)> = slot
            .locals
            .iter()
            .filter(|(name, v)| {
                let indexed = program.procs[slot.set].index.as_ref().is_some_and(|(var, _, _)| var == *name);
                matches!(v, Val::Bool(_) | Val::Int { .. }) && !indexed && *name != witness::INDEX && declared(&locations[slot.set], name)
            })
            .map(|(name, v)| (name.clone(), v.clone()))
            .collect();
        let names: Vec<String> = tracked.iter().map(|(n, _)| n.clone()).collect();
        let found = known_literals.entry(slot.set).or_insert_with(|| literals(&locations[slot.set], &lates[slot.set], &names));
        for ((_, v), values) in tracked.iter().zip(found.iter()) {
            let t = match v {
                Val::Bool(t) | Val::Int { t, .. } => *t,
                _ => continue,
            };
            for (value, places) in values {
                let here: Vec<T> = places.iter().map(|n| { let n = terms.bv(16, *n); terms.eq(slot.pc, n) }).collect();
                let here = terms.or(&here);
                let is = match (v, value) {
                    (Val::Bool(_), Literal::Bool(b)) => if *b { t } else { terms.not(t) },
                    (Val::Int { .. }, Literal::Int(n)) => {
                        let width = terms.width(t);
                        if width > 64 || *n < 0 || (width < 64 && *n >= 1i128 << width) {
                            continue;
                        }
                        let c = terms.bv(width, *n as u64);
                        terms.eq(t, c)
                    }
                    _ => continue,
                };
                shape.push(terms.implies(here, is));
            }
        }
    }
    shape.extend(genuine(&world, terms, &state));
    let (mut transitions, mut mirrored, mut stops) = (Vec::new(), Vec::new(), Vec::new());
    for (slot, mover) in state.slots.iter().enumerate().filter(|_| steps) {
        let first = !world.procs[mover.set].symbolic || state.slots.iter().position(|s| s.set == mover.set) == Some(slot);
        let into = if first { &mut transitions } else { &mut mirrored };
        for (from, location) in locations[mover.set].iter().enumerate() {
            if location.boundary {
                let index_var = program.procs[mover.set].index.as_ref().map(|(var, _, _)| var);
                let run = Run {
                    world: &world,
                    locations: &locations[mover.set],
                    late: &lates[mover.set],
                    types: &types[mover.set],
                    tallied: &tallied,
                    witnesses: &witnesses,
                    index_var,
                    promise: setup.promise,
                    overtakes: &program.overtakes,
                    liveness,
                    slot,
                    idle: program.idle.contains(&program.procs[mover.set].name),
                };
                let (started, before) = (super::solver::tracing().then(std::time::Instant::now), terms.len());
                let (step, stop) = run.transition(terms, &state, from)?;
                super::eval::profile::report(&program.procs[mover.set].name);
                if let Some(started) = started {
                    eprintln!(
                        "danger prove: step of {} at line {}: {} new terms, {:.0} ms",
                        program.procs[mover.set].name,
                        location.line,
                        terms.len() - before,
                        started.elapsed().as_secs_f64() * 1e3
                    );
                }
                into.extend(step);
                stops.push(stop);
            }
        }
    }
    calm(program, &locations, terms, &mut transitions, &stops, &state);
    calm(program, &locations, terms, &mut mirrored, &stops, &state);
    let mut starts = Vec::new();
    for (a, b) in init.slots.iter().zip(&state.slots) {
        starts.extend([terms.eq(a.index, b.index), terms.eq(a.exists, b.exists)]);
    }
    let indexes = program.procs.iter().filter_map(|p| p.index.as_ref()).map(|(var, _, _)| var.clone()).collect();
    let daemons = program.procs.iter().map(|p| p.daemon).collect();
    // An idle process is fair, as in the explorer: its steps carry that no fair process that is not
    // idle can step (`calm`), so it moves once the rest wait.
    let fair = program.procs.iter().map(|p| !p.unfair).collect();
    let idle = program.procs.iter().map(|p| program.idle.contains(&p.name)).collect();
    let system = System {
        world,
        locations,
        state,
        shape,
        init,
        starts,
        start_sites: opening.into_iter().chain(start_sites).collect(),
        start_drawn,
        transitions,
        mirrored,
        stops,
        witnesses,
        graphs,
        daemons,
        fair,
        idle,
        params,
        pinned,
        offsets,
        tallied,
        linked,
        stepped: stepped(program),
        ensured_olds: ensured_olds(program),
        assumed,
        stated,
        bounds,
        limit,
        promise_asks,
        promise_answers,
        promise_measure,
        watched: watched(program),
        unread: unread(program),
        indexes,
        types,
    };
    Ok((system, lates))
}

/// An `idle` process, such as the model clock, steps only where no fair process that is not idle
/// can, and its `danger_rt::quiet()` is true only where no other process can step at all (danger-rt's
/// `others_move`). Here each step of an idle process carries the first, and each `quiet()` it reads is
/// a choice that the second bounds. Both read `enabled` of the steps that the system follows: a
/// process of a set that no slot stands for, or a wait that a step's `enabled` does not see, lets the
/// idle process step more often than the explorer does, so the steps cover every run of the explorer.
fn calm(program: &Program, locations: &[Vec<Location<'_>>], terms: &mut Terms, transitions: &mut [Transition], stops: &[Stop], state: &State) {
    let set = |slot: usize| &program.procs[state.slots[slot].set];
    let idle = |slot: usize| program.idle.contains(&set(slot).name);
    // Its first step only comes to its first statement, and the explorer takes it before anyone
    // moves, so it is no tick and waits for nobody.
    let first = |t: &Transition| locations[state.slots[t.slot].set].get(t.from).is_some_and(|l| l.text == "start");
    for t in transitions.iter_mut().filter(|t| idle(t.slot) && !first(t)) {
        let (mut fair, mut all) = (Vec::new(), Vec::new());
        for stop in stops.iter().filter(|s| s.slot != t.slot && !idle(s.slot)) {
            let mut here = stop.here.clone();
            here.push(stop.enabled);
            let moves = terms.and(&here);
            let still = terms.not(moves);
            all.push(still);
            if !set(stop.slot).unfair {
                fair.push(still);
            }
        }
        let mut more = vec![terms.and(&fair)];
        let nobody = terms.and(&all);
        for q in t.quiet.clone() {
            more.push(terms.implies(q, nobody));
        }
        for only in more {
            t.when.push(only);
            if let Some(bare) = &mut t.bare {
                bare.push(only);
            }
        }
    }
}

pub(super) fn refresh_functions(program: &Program, base: &World) -> World {
    let mut fresh = World::default();
    let _ = items(program, &mut fresh);
    debug_assert!(base.mail.families.is_empty() && base.sets.derived.is_empty());
    World {
        structs: base.structs.clone(),
        enums: base.enums.clone(),
        mail: super::mail::Mail::default(),
        sets: super::sets::Sets::default(),
        functions: fresh.functions,
        trait_methods: base.trait_methods.clone(),
        impl_methods: base.impl_methods.clone(),
        monitors: base.monitors.clone(),
        aliases: base.aliases.clone(),
        constants: base.constants.clone(),
        me: base.me.clone(),
        limits: base.limits.clone(),
        auxes: base.auxes.clone(),
        procs: base.procs.clone(),
        weak: base.weak.clone(),
        tallied: base.tallied.clone(),
        counted: base.counted.clone(),
        uncounted: base.uncounted.clone(),
    }
}

pub(super) fn restep_proc(
    program: &Program,
    system: &System<'_>,
    world: &World,
    terms: &mut Terms,
    proc_idx: usize,
) -> Result<(Vec<Transition>, Vec<Stop>)> {
    let late = Late::default();
    let (mut transitions, mut stops) = (Vec::new(), Vec::new());
    let symbolic = world.procs[proc_idx].symbolic;
    let first_slot = system.state.slots.iter().position(|s| s.set == proc_idx);
    let index_var = program.procs[proc_idx].index.as_ref().map(|(var, _, _)| var);
    for (slot, mover) in system.state.slots.iter().enumerate() {
        if mover.set != proc_idx {
            continue;
        }
        if symbolic && first_slot != Some(slot) {
            continue;
        }
        for (from, location) in system.locations[proc_idx].iter().enumerate() {
            if !location.boundary {
                continue;
            }
            let run = Run {
                world,
                locations: &system.locations[proc_idx],
                late: &late,
                types: &system.types[proc_idx],
                tallied: &system.tallied,
                witnesses: &system.witnesses,
                index_var,
                promise: None,
                overtakes: &program.overtakes,
                liveness: false,
                slot,
                idle: program.idle.contains(&program.procs[proc_idx].name),
            };
            let (step, stop) = run.transition(terms, &system.state, from)?;
            transitions.extend(step);
            stops.push(stop);
        }
    }
    Ok((transitions, stops))
}

pub(super) fn rebuild_init(
    program: &Program,
    world: &World,
    system: &System<'_>,
    terms: &mut Terms,
) -> Result<Option<(State, Vec<Site>, bool)>> {
    if world.procs.iter().any(|p| p.symbolic) {
        return Ok(None);
    }
    let (init, sites, drawn) = initial(program, world, terms, &system.types, &system.tallied, &mut Vec::new(), false)?;
    Ok(Some((init, sites, drawn)))
}

/// `program` without the statements that the chosen variants never reach.
pub fn selected<'p>(program: &'p Program, chosen: &[String]) -> std::borrow::Cow<'p, Program> {
    if program.variants.is_empty() {
        return std::borrow::Cow::Borrowed(program);
    }
    let mut live = program.clone();
    let side = |cond: &Tokens| super::syntax::expression(cond, 0).ok().and_then(|e| decided(&e, program, chosen));
    for proc in &mut live.procs {
        let pruned = crate::ast::walk_mut(&mut proc.body, &mut |s| {
            match &mut s.kind {
                StmtKind::If { cond, then, otherwise } => match side(cond) {
                    Some(true) => *otherwise = None,
                    Some(false) => then.clear(),
                    None => {}
                },
                StmtKind::While { cond, body } if side(cond) == Some(false) => body.clear(),
                _ => {}
            }
            Ok(())
        });
        if pruned.is_err() {
            return std::borrow::Cow::Borrowed(program);
        }
    }
    std::borrow::Cow::Owned(live)
}

/// What the choice of variants alone says of `e`.
fn decided(e: &Expr, program: &Program, chosen: &[String]) -> Option<bool> {
    let of = |e: &Expr| decided(e, program, chosen);
    match &*e.kind {
        ExprKind::Bool(b) => Some(*b),
        ExprKind::Name(name) => program.variants.iter().any(|v| v.name == *name).then(|| chosen.contains(name)),
        ExprKind::Unary('!', e) => of(e).map(|b| !b),
        ExprKind::Block(b) if b.stmts.is_empty() => of(b.value.as_ref()?),
        ExprKind::Binary(op, a, b) if op == "&&" || op == "||" => match (of(a), of(b)) {
            (Some(x), _) | (_, Some(x)) if x == (op == "||") => Some(x),
            (Some(_), Some(x)) => Some(x),
            _ => None,
        },
        _ => None,
    }
}

fn refinement(r: &crate::ast::Refines) -> String {
    format!("the refinement of `{}`", r.spec)
}

fn unread(program: &Program) -> Vec<String> {
    program
        .refinements
        .iter()
        .filter(|r| crate::spec_proof::evaluated(program, r).is_err())
        .map(refinement)
        .collect()
}

/// The names that `tokens` reads, without the types it converts to.
fn named(tokens: &Tokens) -> Vec<&Token> {
    let mut out = crate::sema::free_identifiers(tokens);
    out.retain(|t| !t.is("as") && !matches!(parse_ty(&t.text), Ty::Int(..) | Ty::Bool));
    out
}

fn watched(program: &Program) -> Vec<(String, Tokens)> {
    let mut out = Vec::new();
    for p in &program.properties {
        out.extend(p.formula.parts().into_iter().map(|expr| {
            let expr = match (&p.forall, expr.first()) {
                (Some((var, range)), Some(t)) => crate::sugar::toks(&format!("({}).all(|{var}| {{ {} }})", render(range), render(expr)), t.line),
                _ => expr.clone(),
            };
            (p.name.clone(), expr)
        }));
    }
    out.extend(program.refinements.iter().filter_map(|r| Some((refinement(r), crate::spec_proof::evaluated(program, r).ok()?.1))));
    let params: BTreeSet<&str> = program.params.iter().map(|p| p.name.as_str()).collect();
    for c in program.models.iter().flat_map(|m| &m.constraints) {
        if !named(c).iter().all(|t| params.contains(t.text.as_str())) {
            out.push(("a constraint".into(), c.clone()));
        }
    }
    out
}

fn ensured_olds(program: &Program) -> Vec<BTreeMap<(String, String), Vec<super::facts::Order>>> {
    use super::facts::Order;
    program
        .procs
        .iter()
        .map(|proc| {
            let mut found: BTreeMap<(String, String), Vec<Order>> = BTreeMap::new();
            crate::ast::walk(&proc.body, &mut |s| {
                let StmtKind::Aux(tokens) = &s.kind else { return };
                for w in tokens.windows(3) {
                    let (a, op, b) = (&w[0].text, w[1].text.as_str(), &w[2].text);
                    let entry = if a.strip_prefix("__old_") == Some(b.as_str()) {
                        let ord = match op {
                            "==" => Some(Order::Eq),
                            "!=" => Some(Order::Ne),
                            "<" => Some(Order::Lt),
                            "<=" => Some(Order::Le),
                            ">" => Some(Order::Gt),
                            ">=" => Some(Order::Ge),
                            _ => None,
                        };
                        ord.map(|o| (a, b, o))
                    } else if b.strip_prefix("__old_") == Some(a.as_str()) {
                        let ord = match op {
                            "==" => Some(Order::Eq),
                            "!=" => Some(Order::Ne),
                            "<" => Some(Order::Gt),
                            "<=" => Some(Order::Ge),
                            ">" => Some(Order::Lt),
                            ">=" => Some(Order::Le),
                            _ => None,
                        };
                        ord.map(|o| (b, a, o))
                    } else {
                        None
                    };
                    if let Some((old, var, ord)) = entry {
                        let list = found.entry((old.clone(), var.clone())).or_default();
                        if !list.contains(&ord) {
                            list.push(ord);
                        }
                    }
                }
            });
            found
        })
        .collect()
}

fn stepped(program: &Program) -> Vec<BTreeSet<String>> {
    let of = |proc: &crate::ast::Proc| {
        let mut found = BTreeSet::new();
        crate::ast::walk(&proc.body, &mut |s| {
            let tokens = crate::lexer::lex(&s.source).unwrap_or_default();
            found.extend(tokens.windows(2).filter(|w| w[0].is_ident() && w[1].is("+=")).map(|w| w[0].text.clone()));
            let again = tokens.windows(4).filter(|w| w[0].is_ident() && w[1].is("=") && w[2].text == w[0].text && w[3].is("+"));
            found.extend(again.map(|w| w[0].text.clone()));
        });
        found
    };
    program.procs.iter().map(of).collect()
}

/// Where the step from `l` may go: a location, or the end (`None`).
fn next(l: &Location<'_>) -> Vec<Option<usize>> {
    match l.term {
        Term::Goto(to) => vec![Some(to)],
        Term::Branch(_, yes, no) => match l.decided {
            Some(true) => vec![Some(yes)],
            Some(false) => vec![Some(no)],
            None => vec![Some(yes), Some(no)],
        },
        Term::Done => vec![None],
        Term::Open => Vec::new(),
    }
}

/// The locations, and whether the end, that a path from `from` reaches without passing `avoid`.
fn reached(all: &[Location<'_>], from: &[Option<usize>], avoid: &BTreeSet<usize>) -> (BTreeSet<usize>, bool) {
    let (mut seen, mut end) = (BTreeSet::new(), false);
    let mut left: Vec<Option<usize>> = from.to_vec();
    while let Some(at) = left.pop() {
        match at {
            None => end = true,
            Some(at) if !avoid.contains(&at) && seen.insert(at) => left.extend(next(&all[at])),
            Some(_) => {}
        }
    }
    (seen, end)
}

/// The places of a process that stand for `in_set` of where it is once the effects of a list are done: the
/// places of the lists whose process goes on at one of those, beside them. `end` is whether the end is one.
fn with_lists(late: &Late<'_>, mut places: BTreeSet<usize>, end: bool, done: u64) -> Vec<u64> {
    let lists: Vec<u64> = late.leads().filter(|(_, to)| to.map_or(end, |to| places.contains(&to))).map(|(k, _)| k).collect();
    places.extend(lists.iter().map(|k| *k as usize));
    places.into_iter().map(|k| k as u64).chain(end.then_some(done)).collect()
}

/// The places where a process stands once it has run the code of one of `marks`: where a path from their
/// steps leads. That is every place after them, whichever branch was taken, so it holds wherever the code ran.
fn past(all: &[Location<'_>], late: &Late<'_>, marks: &[usize]) -> Vec<u64> {
    let from: Vec<Option<usize>> = marks.iter().flat_map(|m| next(&all[*m])).collect();
    let (seen, end) = reached(all, &from, &BTreeSet::new());
    with_lists(late, seen, end, all.len() as u64)
}

/// A literal that a local may be known to hold.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Literal {
    Bool(bool),
    Int(i128),
}

fn literal(tokens: &[Token]) -> Option<Literal> {
    match tokens {
        [t] if t.is("true") => Some(Literal::Bool(true)),
        [t] if t.is("false") => Some(Literal::Bool(false)),
        [t] if t.kind == crate::lexer::Kind::Literal => {
            let text: String = t.text.chars().filter(|c| *c != '_').collect();
            let end = text.find(|c: char| !c.is_ascii_digit()).unwrap_or(text.len());
            let (num, suffix) = text.split_at(end);
            let known = ["", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize"];
            (known.contains(&suffix) && !num.is_empty()).then(|| num.parse().ok().map(Literal::Int)).flatten()
        }
        _ => None,
    }
}

/// What a statement sets a local to.
#[derive(Clone, PartialEq, Debug)]
enum Set {
    Literal(Literal),
    /// The value of another local.
    Copy(String),
    /// Something else, or it may.
    Other,
}

/// What a statement does to the local `name`, or `None` if it leaves it as it was.
fn sets(s: &Stmt, name: &str) -> Option<Set> {
    let value = |tokens: &[Token]| match tokens {
        [t] if t.is_ident() && !t.is("true") && !t.is("false") && !t.is(name) => Set::Copy(t.text.clone()),
        _ => literal(tokens).map_or(Set::Other, Set::Literal),
    };
    // In Rust code: `name = VALUE;` as a whole statement at the top, or any other write of `name`.
    let written = |tokens: &[Token], top: bool| -> Option<Set> {
        let (mut out, mut depth) = (None, 0i32);
        for (k, t) in tokens.iter().enumerate() {
            depth += i32::from(t.is("{")) - i32::from(t.is("}"));
            if !t.is(name) {
                continue;
            }
            let before = k.checked_sub(1).map(|b| &tokens[b]);
            if before.is_some_and(|b| b.is("mut") || b.is("let")) {
                return Some(Set::Other);
            }
            let after = tokens.get(k + 1);
            let assigns = after.is_some_and(|a| ["=", "+=", "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<=", ">>="].iter().any(|op| a.is(op)));
            if !assigns {
                continue;
            }
            let starts = before.is_none_or(|b| b.is(";") || b.is("{") || b.is("}"));
            let end = tokens[k + 2..].iter().position(|t| t.is(";")).map(|e| k + 2 + e);
            match (after.is_some_and(|a| a.is("=")) && starts && top && depth == 0, end) {
                (true, Some(e)) => out = Some(value(&tokens[k + 2..e])),
                _ => return Some(Set::Other),
            }
        }
        out
    };
    match &s.kind {
        StmtKind::Let { name: n, rhs, .. } if n == name => Some(match rhs {
            Rhs::Expr(e) => value(e),
            Rhs::Op(_) => Set::Other,
        }),
        StmtKind::Assign { name: n, .. } if n == name => Some(Set::Other),
        StmtKind::Rust(tokens) => written(tokens, true),
        _ => {
            let mut set = false;
            crate::ast::walk(std::slice::from_ref(s), &mut |inner| {
                set |= match &inner.kind {
                    StmtKind::Let { name: n, .. } | StmtKind::Assign { name: n, .. } => n == name,
                    StmtKind::Rust(tokens) => written(tokens, false).is_some(),
                    _ => false,
                };
            });
            set.then_some(Set::Other)
        }
    }
}

/// Whether `name` is a local that a `let` of the process's own code declares, and no `for` counts with: the
/// steps keep others (a `for`'s `__end_` bound, what a lock or a receive binds) that no statement here sets.
fn declared(all: &[Location<'_>], name: &str) -> bool {
    let mut lets = false;
    for l in all {
        for code in &l.code {
            match code {
                Code::Stmt(s) => crate::ast::walk(std::slice::from_ref(*s), &mut |inner| {
                    if let StmtKind::Let { name: n, .. } = &inner.kind {
                        lets |= n == name;
                    }
                }),
                Code::Start { var, .. } | Code::Next { var, .. } if var == name || format!("__end_{var}") == name => return false,
                _ => {}
            }
        }
    }
    lets
}

/// For each of the locals `names`, each literal, and the places (boundaries, the
/// lists of late effects, the end) where every path from the start last set the local to that literal, or to a
/// local that held it.
fn literals(all: &[Location<'_>], late: &Late<'_>, names: &[String]) -> Vec<BTreeMap<Literal, Vec<u64>>> {
    // What a step knows of each local on arriving at each location: `Some(v)` that it holds `v`.
    type Known = Option<Vec<Option<Literal>>>;
    let mut known: Vec<Known> = vec![None; all.len()];
    let mut end: Known = None;
    if all.is_empty() || names.is_empty() {
        return vec![BTreeMap::new(); names.len()];
    }
    let index = |n: &str| names.iter().position(|m| m == n);
    // Nothing is said of a local before the code sets it: a run's first state and the explorer's need not agree
    // on what one not yet set holds.
    known[0] = Some(vec![None; names.len()]);
    let mut left = vec![0usize];
    while let Some(at) = left.pop() {
        let Some(mut now) = known[at].clone() else { continue };
        let l = &all[at];
        match &l.head {
            Head::Op(_, Some(n)) => {
                if let Some(k) = index(n) {
                    now[k] = None;
                }
            }
            Head::Receive { .. } => now.iter_mut().for_each(|v| *v = None),
            _ => {}
        }
        for code in &l.code {
            match code {
                Code::Stmt(s) => {
                    let before = now.clone();
                    for (k, name) in names.iter().enumerate() {
                        match sets(s, name) {
                            None => {}
                            Some(Set::Literal(v)) => now[k] = Some(v),
                            Some(Set::Copy(from)) => now[k] = index(&from).and_then(|f| before[f]),
                            Some(Set::Other) => now[k] = None,
                        }
                    }
                }
                Code::Start { var, .. } | Code::Next { var, .. } => {
                    for n in [var.clone(), format!("__end_{var}")] {
                        if let Some(k) = index(&n) {
                            now[k] = None;
                        }
                    }
                }
                Code::Dispatch { .. } | Code::Pick { .. } => now.iter_mut().for_each(|v| *v = None),
                _ => {}
            }
        }
        // A branch on a bool local itself tells each side what it is.
        let on = |now: &mut Vec<Option<Literal>>, yes: bool| {
            let Term::Branch(cond, _, _) = &l.term else { return };
            let (name, value) = match cond.as_slice() {
                [t] => (t, yes),
                [b, t] if b.is("!") => (t, !yes),
                _ => return,
            };
            if let Some(k) = index(&name.text) {
                now[k] = Some(Literal::Bool(value));
            }
        };
        let sides: Vec<(Option<usize>, Vec<Option<Literal>>)> = match l.term {
            Term::Branch(_, yes, no) if yes != no => next(l)
                .into_iter()
                .map(|to| {
                    let mut side = now.clone();
                    on(&mut side, to == Some(yes));
                    (to, side)
                })
                .collect(),
            _ => next(l).into_iter().map(|to| (to, now.clone())).collect(),
        };
        for (to, now) in sides {
            let slot = match to {
                Some(to) => &mut known[to],
                None => &mut end,
            };
            let met: Vec<Option<Literal>> = match slot {
                None => now,
                Some(was) => was.iter().zip(&now).map(|(a, b)| if a == b { *a } else { None }).collect(),
            };
            if slot.as_ref() != Some(&met) {
                *slot = Some(met);
                if let Some(to) = to {
                    left.push(to);
                }
            }
        }
    }
    let lists: Vec<(u64, Known)> = late.leads().map(|(k, to)| (k, to.map_or(end.clone(), |to| known[to].clone()))).collect();
    let mut places: Vec<(u64, Known)> = all.iter().enumerate().filter(|(_, l)| l.boundary || l.cut).map(|(k, _)| (k as u64, known[k].clone())).collect();
    places.retain(|(k, _)| !lists.iter().any(|(n, _)| n == k));
    places.extend(lists);
    places.push((all.len() as u64, end));
    let mut out: Vec<BTreeMap<Literal, Vec<u64>>> = vec![BTreeMap::new(); names.len()];
    for (k, v) in places {
        for (n, v) in v.into_iter().flatten().enumerate() {
            if let Some(v) = v {
                out[n].entry(v).or_default().push(k);
            }
        }
    }
    out
}

/// For each label, the places at it or that every path from the start to them passes it at.
fn after_labels(all: &[Location<'_>], late: &Late<'_>) -> BTreeMap<String, Vec<u64>> {
    let mut labels: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (k, l) in all.iter().enumerate() {
        if let Some(label) = &l.label {
            labels.entry(label.clone()).or_default().insert(k);
        }
    }
    let (every, end) = reached(all, &[Some(0)], &BTreeSet::new());
    labels
        .into_iter()
        .map(|(name, marks)| {
            let (without, end_without) = reached(all, &[Some(0)], &marks);
            let within: BTreeSet<usize> = every.difference(&without).copied().collect();
            (name, with_lists(late, within, end && !end_without, all.len() as u64))
        })
        .collect()
}

fn positions(all: &[Location<'_>], labels: &BTreeMap<String, Vec<u64>>) -> Vec<Position> {
    let here: Vec<(usize, &Location<'_>)> = all.iter().enumerate().filter(|(_, l)| l.boundary).collect();
    let names: Vec<&str> = here.iter().map(|(_, l)| crate::positions::name(&l.text, matches!(l.head, Head::Lock { .. }))).collect();
    let numbers = crate::positions::numbered(&names);
    let label = |l: &Location<'_>| l.label.clone().filter(|name| labels[name].len() == 1);
    here.iter().zip(&names).zip(numbers).map(|(((k, l), statement), nth)| Position { at: *k as u64, label: label(l), statement: (*statement).to_owned(), nth }).collect()
}

const ASSIGNS: [&str; 9] = ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="];

/// `names` and every local that `proc` computes one of them from.
fn sources(proc: &crate::ast::Proc, mut names: BTreeSet<String>) -> BTreeSet<String> {
    let mut assigned: Vec<(String, Vec<String>)> = Vec::new();
    crate::ast::walk(&proc.body, &mut |s| {
        let tokens = crate::lexer::lex(&s.source).unwrap_or_default();
        let name = match &s.kind {
            StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } => name,
            StmtKind::Rust(_) if tokens.len() > 2 && tokens[0].is_ident() && ASSIGNS.iter().any(|op| tokens[1].is(op)) => &tokens[0].text,
            _ => return,
        };
        assigned.push((name.clone(), named(&tokens).into_iter().map(|t| t.text.clone()).collect()));
    });
    loop {
        let before = names.len();
        for (name, from) in &assigned {
            if names.contains(name) {
                names.extend(from.iter().cloned());
            }
        }
        if names.len() == before {
            return names;
        }
    }
}

fn linked(program: &Program) -> Vec<BTreeSet<String>> {
    let outside: BTreeSet<&str> =
        program.shared.iter().map(|s| s.name.as_str()).chain(program.auxes.iter().map(|a| a.name.as_str())).collect();
    let claims = program.invariants.iter().chain(&program.lemmas).chain(&program.transitions);
    let claimed: BTreeSet<String> = claims.flat_map(|c| c.expr.windows(2)).filter(|w| w[0].is(".") && w[1].is_ident()).map(|w| w[1].text.clone()).collect();
    let of = |proc: &crate::ast::Proc| {
        let (mut guards, mut found) = (BTreeSet::new(), sources(proc, claimed.clone()));
        crate::ast::walk(&proc.body, &mut |s| {
            if let StmtKind::Lock { guard, index, .. } = &s.kind {
                guards.insert(guard.clone());
                found.extend(index.iter().flatten().filter(|t| t.is_ident()).map(|t| t.text.clone()));
            }
        });
        found.extend(proc.index.iter().map(|(var, _, _)| var.clone()));
        crate::ast::walk(&proc.body, &mut |s| {
            let tokens = crate::lexer::lex(&s.source).unwrap_or_default();
            let names: Vec<&str> = tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.as_str()).collect();
            if let StmtKind::Receive { arms, .. } = &s.kind {
                for t in arms.iter().flat_map(|a| a.guard.iter().flatten()).filter(|t| t.is_ident()) {
                    found.insert(t.text.clone());
                }
            }
            if s.op().is_some() || matches!(s.kind, StmtKind::Send { .. } | StmtKind::Receive { .. }) || names.iter().any(|n| outside.contains(n) || guards.contains(*n)) {
                found.extend(names.iter().map(|n| (*n).to_owned()));
                match &s.kind {
                    StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } => {
                        found.insert(name.clone());
                    }
                    _ => {}
                }
            }
        });
        found
    };
    program.procs.iter().map(of).collect()
}

struct ConstDecl {
    name: String,
    module: Option<String>,
    ty: Ty,
    value: Tokens,
    line: u32,
}

type ScopedUses = (Option<String>, Vec<(String, Option<String>)>);

#[derive(Default)]
struct Collected {
    consts: Vec<ConstDecl>,
    uses: Vec<ScopedUses>,
}

fn items(program: &Program, world: &mut World) -> Collected {
    let refined: Vec<_> = program.refinements.iter().filter_map(|r| crate::spec_proof::evaluated(program, r).ok()).flat_map(|(items, _)| items).collect();
    let all: Vec<&RustItem> = program.rust_items.iter().chain(&refined).collect();
    let mut collected = Collected::default();
    register_items(&all, None, world, &mut collected);
    for (scope, entries) in &collected.uses {
        apply_uses_items(scope.as_deref(), entries, world);
    }
    for m in &program.monitors {
        let state_enum = format!("__{}State", m.name);
        let struct_name = format!("__{}Monitor", m.name);
        let variants: Vec<Variant> = m.states.iter().map(|s| (s.name.clone(), Vec::new())).collect();
        world.enums.insert(state_enum.clone(), variants);
        let mut fields = vec![("state".to_owned(), Ty::Struct(state_enum.clone()))];
        let mut vars = Vec::new();
        for v in &m.vars {
            let ty = parse_ty(&render(&v.ty));
            fields.push((v.name.clone(), ty.clone()));
            vars.push((v.name.clone(), ty, v.init.clone()));
        }
        world.structs.insert(struct_name.clone(), fields);
        world.monitors.insert(
            struct_name,
            MonitorDef {
                state_enum,
                observes: parse_ty(&render(&m.observes)),
                start: m.start,
                vars,
                states: m.states.clone(),
            },
        );
    }
    collected
}

fn is_cfg_test(attrs: &[Token]) -> bool {
    attrs.windows(7).any(|w| {
        w[0].is("#") && w[1].is("[") && w[2].is("cfg") && w[3].is("(") && w[4].is("test") && w[5].is(")") && w[6].is("]")
    })
}

fn strip_inner_attrs(tokens: Vec<Token>) -> Vec<Token> {
    let mut i = 0;
    while tokens.get(i).is_some_and(|t| t.is("#"))
        && tokens.get(i + 1).is_some_and(|t| t.is("!"))
        && tokens.get(i + 2).is_some_and(|t| t.is("["))
    {
        i += 2;
        let mut depth = 0i32;
        while let Some(t) = tokens.get(i) {
            depth += i32::from(t.is("[")) - i32::from(t.is("]"));
            i += 1;
            if depth == 0 {
                break;
            }
        }
    }
    tokens.into_iter().skip(i).collect()
}

fn mod_items(item: &RustItem) -> Vec<RustItem> {
    let tokens = if let Some(src) = &item.module_source {
        let Ok(tokens) = crate::lexer::lex(src) else { return Vec::new() };
        strip_inner_attrs(tokens)
    } else {
        let Some(open) = item.body.iter().position(|t| t.is("{")) else { return Vec::new() };
        let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { return Vec::new() };
        strip_inner_attrs(item.body[open + 1..close].to_vec())
    };
    match crate::parser::parse(tokens.clone()) {
        Ok(p) => p.rust_items,
        Err(_) => split_impl_items(&tokens)
            .into_iter()
            .map(|(attrs, keyword, name, body)| RustItem {
                module_source: None,
                attrs,
                body,
                only: None,
                keyword,
                name,
                inlined: false,
                contract: crate::ast::FnContract::default(),
            })
            .collect(),
    }
}

fn qualify_name(prefix: Option<&str>, name: &str) -> String {
    match prefix {
        Some(p) => format!("{p}::{name}"),
        None => name.to_owned(),
    }
}

fn qualify_ty(ty: Ty, prefix: Option<&str>, local_types: &BTreeSet<String>) -> Ty {
    let Some(p) = prefix else { return ty };
    match ty {
        Ty::Struct(s) if !s.contains("::") && local_types.contains(&s) => Ty::Struct(format!("{p}::{s}")),
        Ty::Array(elem, len) => Ty::Array(Box::new(qualify_ty(*elem, prefix, local_types)), len),
        Ty::Slice(elem) => Ty::Slice(Box::new(qualify_ty(*elem, prefix, local_types))),
        Ty::Option(inner) => Ty::Option(Box::new(qualify_ty(*inner, prefix, local_types))),
        Ty::Result(good, bad) => Ty::Result(
            Box::new(qualify_ty(*good, prefix, local_types)),
            Box::new(qualify_ty(*bad, prefix, local_types)),
        ),
        Ty::Tuple(parts) => Ty::Tuple(parts.into_iter().map(|t| qualify_ty(t, prefix, local_types)).collect()),
        Ty::Set(key) => Ty::Set(Box::new(qualify_ty(*key, prefix, local_types))),
        other => other,
    }
}

fn register_items(items: &[&RustItem], prefix: Option<&str>, world: &mut World, collected: &mut Collected) {
    let local_types: BTreeSet<String> = items
        .iter()
        .filter(|i| !is_cfg_test(&i.attrs) && i.only != Some(crate::ast::Only::Native))
        .filter(|i| matches!(i.keyword.as_str(), "struct" | "enum"))
        .filter_map(|i| i.name.clone())
        .collect();
    for item in items {
        if is_cfg_test(&item.attrs) || item.only == Some(crate::ast::Only::Native) {
            continue;
        }
        let name = item.name.clone().unwrap_or_default();
        match item.keyword.as_str() {
            "enum" => {
                if let Some(mut vs) = variants(&item.body) {
                    for (_, fields) in &mut vs {
                        for (_, ty) in fields {
                            *ty = qualify_ty(ty.clone(), prefix, &local_types);
                        }
                    }
                    world.enums.insert(qualify_name(prefix, &name), vs);
                }
            }
            "struct" => {
                let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
                let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { continue };
                let fields: Vec<(String, Ty)> = typed(crate::messages::named_fields(&item.body[open + 1..close]))
                    .into_iter()
                    .map(|(f, ty)| (f, qualify_ty(ty, prefix, &local_types)))
                    .collect();
                world.structs.insert(qualify_name(prefix, &name), fields);
            }
            "fn" => {
                if let Some(mut f) = method_fn(&item.body, None, prefix.map(str::to_owned)) {
                    for (_, _, ty) in &mut f.params {
                        *ty = qualify_ty(ty.clone(), prefix, &local_types);
                    }
                    f.result = qualify_ty(f.result, prefix, &local_types);
                    f.contract = item.contract.clone();
                    let qname = qualify_name(prefix, &name);
                    f.proved_summary = super::contracts::is_proved(&qname) || super::contracts::is_proved(&name);
                    world.functions.insert(qname, f);
                }
            }
            "const" | "static" => {
                if item.keyword == "static" && item.body.iter().take_while(|t| !t.is(":")).any(|t| t.is("mut")) {
                    continue;
                }
                let line = item.body.first().map_or(0, |t| t.line);
                let parts = (item.body.iter().position(|t| t.is(":")), item.body.iter().position(|t| t.is("=")));
                let (Some(colon), Some(equals)) = parts else { continue };
                let ty = qualify_ty(parse_ty(&render(&item.body[colon + 1..equals])), prefix, &local_types);
                let end = item.body.iter().rposition(|t| t.is(";")).unwrap_or(item.body.len());
                collected.consts.push(ConstDecl {
                    name: qualify_name(prefix, &name),
                    module: prefix.map(str::to_owned),
                    ty,
                    value: item.body[equals + 1..end].to_vec(),
                    line,
                });
            }
            "impl" => register_impl(item, prefix, &local_types, world, collected),
            "mod" => {
                if name.is_empty() {
                    continue;
                }
                let sub_prefix = qualify_name(prefix, &name);
                let sub_items = mod_items(item);
                let sub_refs: Vec<&RustItem> = sub_items.iter().collect();
                register_items(&sub_refs, Some(&sub_prefix), world, collected);
            }
            _ => {}
        }
    }
    let mut scope_uses = Vec::new();
    for item in items {
        if !is_cfg_test(&item.attrs) && item.only != Some(crate::ast::Only::Native) && item.keyword == "use" {
            scope_uses.extend(parse_use_entries(&item.body));
        }
    }
    if !scope_uses.is_empty() {
        apply_uses_items(prefix, &scope_uses, world);
        collected.uses.push((prefix.map(str::to_owned), scope_uses));
    }
}

fn path_tokens(path: &str) -> Vec<(crate::lexer::Kind, String)> {
    let mut out = Vec::new();
    for (i, seg) in path.split("::").enumerate() {
        if i > 0 {
            out.push((crate::lexer::Kind::Punct, "::".to_owned()));
        }
        out.push((crate::lexer::Kind::Ident, seg.to_owned()));
    }
    out
}

fn substitute_self(tokens: &[Token], replacement: &[(crate::lexer::Kind, String)]) -> Tokens {
    let mut out = Vec::with_capacity(tokens.len());
    for (i, t) in tokens.iter().enumerate() {
        let after_dot = i > 0 && tokens[i - 1].is(".");
        if !after_dot && t.is_ident() && t.text == "Self" {
            for (kind, text) in replacement {
                out.push(Token { kind: *kind, text: text.clone(), line: t.line });
            }
        } else {
            out.push(t.clone());
        }
    }
    out
}

fn split_impl_items(tokens: &[Token]) -> Vec<(Tokens, String, Option<String>, Tokens)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let mut attrs = Vec::new();
        while tokens.get(i).is_some_and(|t| t.is("#")) && tokens.get(i + 1).is_some_and(|t| t.is("[")) {
            attrs.push(tokens[i].clone());
            i += 1;
            let mut depth = 0i32;
            while let Some(t) = tokens.get(i) {
                depth += i32::from(t.is("[")) - i32::from(t.is("]"));
                attrs.push(t.clone());
                i += 1;
                if depth == 0 {
                    break;
                }
            }
        }
        if i >= tokens.len() {
            break;
        }
        let start = i;
        let mut kw_pos = i;
        if tokens.get(kw_pos).is_some_and(|t| t.is("pub")) {
            kw_pos += 1;
            if tokens.get(kw_pos).is_some_and(|t| t.is("(")) {
                let mut depth = 0i32;
                while let Some(t) = tokens.get(kw_pos) {
                    depth += i32::from(t.is("(")) - i32::from(t.is(")"));
                    kw_pos += 1;
                    if depth == 0 {
                        break;
                    }
                }
            }
        }
        while let Some(t) = tokens.get(kw_pos) {
            if matches!(t.text.as_str(), "const" | "unsafe" | "async")
                && tokens.get(kw_pos + 1).is_some_and(|n| matches!(n.text.as_str(), "fn" | "unsafe" | "async" | "extern"))
            {
                kw_pos += 1;
            } else if t.is("extern") {
                kw_pos += 1;
                if tokens.get(kw_pos).is_some_and(|n| n.kind == crate::lexer::Kind::Literal) {
                    kw_pos += 1;
                }
            } else {
                break;
            }
        }
        let kw = tokens.get(kw_pos).map(|t| t.text.clone()).unwrap_or_default();
        let name = tokens.get(kw_pos + 1).filter(|t| t.is_ident()).map(|t| t.text.clone());
        let ends_at_semi_only = matches!(kw.as_str(), "use" | "const" | "static" | "type");
        let mut depth = 0i32;
        let mut j = kw_pos;
        while let Some(t) = tokens.get(j) {
            if t.kind != crate::lexer::Kind::Literal {
                if matches!(t.text.as_str(), "(" | "[" | "{") {
                    depth += 1;
                } else if matches!(t.text.as_str(), ")" | "]" | "}") {
                    depth -= 1;
                    if depth == 0 && t.is("}") && !ends_at_semi_only {
                        j += 1;
                        break;
                    }
                } else if depth == 0 && t.is(";") {
                    j += 1;
                    break;
                }
            }
            j += 1;
        }
        if j <= start {
            i += 1;
            continue;
        }
        out.push((attrs, kw, name, tokens[start..j].to_vec()));
        i = j;
    }
    out
}

pub(super) fn inherent_impl_ty(item: &RustItem) -> Option<(String, usize, usize)> {
    if item.keyword != "impl" {
        return None;
    }
    let open = item.body.iter().position(|t| t.is("{"))?;
    let close = item.body.iter().rposition(|t| t.is("}"))?;
    if close <= open {
        return None;
    }
    let header = &item.body[..open];
    let impl_pos = header.iter().position(|t| t.is("impl"))?;
    if header[impl_pos..].iter().any(|t| t.is("<") || t.is("where") || t.is("for")) {
        return None;
    }
    let ty_tokens = &header[impl_pos + 1..];
    if ty_tokens.is_empty()
        || ty_tokens.len().is_multiple_of(2)
        || !ty_tokens.iter().enumerate().all(|(i, t)| if i % 2 == 0 { t.is_ident() } else { t.is("::") })
    {
        return None;
    }
    let mut raw_ty: String = ty_tokens.iter().map(|t| t.text.as_str()).collect();
    while let Some(rest) = raw_ty.strip_prefix("self::").or_else(|| raw_ty.strip_prefix("crate::")) {
        raw_ty = rest.to_owned();
    }
    Some((raw_ty, open, close))
}

fn register_impl(
    item: &RustItem,
    prefix: Option<&str>,
    local_types: &BTreeSet<String>,
    world: &mut World,
    collected: &mut Collected,
) {
    let Some(open) = item.body.iter().position(|t| t.is("{")) else { return };
    let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { return };
    let header = &item.body[..open];
    let Some(impl_pos) = header.iter().position(|t| t.is("impl")) else { return };
    if header[impl_pos..].iter().any(|t| t.is("<") || t.is("where")) {
        return;
    }
    let ty_tokens = if let Some(for_pos) = header.iter().position(|t| t.is("for")) {
        let trait_tokens = &header[impl_pos + 1..for_pos];
        if !trait_tokens.last().is_some_and(|t| t.is("Default")) {
            return;
        }
        &header[for_pos + 1..]
    } else {
        &header[impl_pos + 1..]
    };
    if ty_tokens.is_empty()
        || ty_tokens.len().is_multiple_of(2)
        || !ty_tokens.iter().enumerate().all(|(i, t)| if i % 2 == 0 { t.is_ident() } else { t.is("::") })
    {
        return;
    }
    let mut raw_ty: String = ty_tokens.iter().map(|t| t.text.as_str()).collect();
    while let Some(rest) = raw_ty.strip_prefix("self::").or_else(|| raw_ty.strip_prefix("crate::")) {
        raw_ty = rest.to_owned();
    }
    let full_ty = if !raw_ty.contains("::") {
        qualify_name(prefix, &raw_ty)
    } else {
        raw_ty
    };
    let self_replacement = path_tokens(&full_ty);
    let inner = &item.body[open + 1..close];
    for (attrs, kw, name, body) in split_impl_items(inner) {
        if is_cfg_test(&attrs) {
            continue;
        }
        let body = substitute_self(&body, &self_replacement);
        match kw.as_str() {
            "fn" => {
                let Some(fn_name) = name else { continue };
                let qname = format!("{full_ty}::{fn_name}");
                let mut combined = substitute_self(&attrs, &self_replacement);
                combined.extend(body.clone());
                let contract = crate::parser::parse_linked(combined)
                    .ok()
                    .and_then(|p| p.rust_items.into_iter().next())
                    .map(|m| m.contract)
                    .unwrap_or_default();
                if let Some(mut f) = method_fn(&body, Some(&full_ty), prefix.map(str::to_owned)) {
                    for (_, _, ty) in &mut f.params {
                        *ty = qualify_ty(ty.clone(), prefix, local_types);
                    }
                    f.result = qualify_ty(f.result, prefix, local_types);
                    f.contract = contract;
                    f.proved_summary = super::contracts::is_proved(&qname);
                    world.functions.insert(qname, f);
                }
            }
            "const" => {
                let Some(const_name) = name else { continue };
                let line = body.first().map_or(0, |t| t.line);
                let parts = (body.iter().position(|t| t.is(":")), body.iter().position(|t| t.is("=")));
                let (Some(colon), Some(equals)) = parts else { continue };
                let ty = qualify_ty(parse_ty(&render(&body[colon + 1..equals])), prefix, local_types);
                let end = body.iter().rposition(|t| t.is(";")).unwrap_or(body.len());
                collected.consts.push(ConstDecl {
                    name: format!("{full_ty}::{const_name}"),
                    module: prefix.map(str::to_owned),
                    ty,
                    value: body[equals + 1..end].to_vec(),
                    line,
                });
            }
            _ => {}
        }
    }
}

fn parse_use_entries(body: &[Token]) -> Vec<(String, Option<String>)> {
    let mut i = 0;
    if body.get(i).is_some_and(|t| t.is("pub")) {
        i += 1;
        if body.get(i).is_some_and(|t| t.is("(")) {
            let mut depth = 0i32;
            while let Some(t) = body.get(i) {
                depth += i32::from(t.is("(")) - i32::from(t.is(")"));
                i += 1;
                if depth == 0 {
                    break;
                }
            }
        }
    }
    if !body.get(i).is_some_and(|t| t.is("use")) {
        return Vec::new();
    }
    i += 1;
    let mut end = body.len();
    if end > i && body[end - 1].is(";") {
        end -= 1;
    }
    let mut out = Vec::new();
    expand_use_tree("", &body[i..end], &mut out);
    out
}

fn join_use_path(prefix: &str, tail: &str) -> String {
    match (prefix.is_empty(), tail.is_empty()) {
        (true, _) => tail.to_owned(),
        (_, true) => prefix.to_owned(),
        (false, false) => format!("{prefix}::{tail}"),
    }
}

fn expand_use_tree(prefix: &str, tokens: &[Token], out: &mut Vec<(String, Option<String>)>) {
    let mut slice = tokens;
    while slice.first().is_some_and(|t| t.is("::")) {
        slice = &slice[1..];
    }
    if slice.is_empty() {
        return;
    }
    let mut depth = 0i32;
    let open = slice.iter().position(|t| {
        if t.is("{") && depth == 0 {
            return true;
        }
        depth += i32::from(matches!(t.text.as_str(), "(" | "[" | "{"))
            - i32::from(matches!(t.text.as_str(), ")" | "]" | "}"));
        false
    });
    if let Some(open) = open {
        let Some(close) = slice.iter().rposition(|t| t.is("}")) else { return };
        let mut head_toks = &slice[..open];
        while head_toks.last().is_some_and(|t| t.is("::")) {
            head_toks = &head_toks[..head_toks.len() - 1];
        }
        let head: String = head_toks.iter().map(|t| t.text.as_str()).collect();
        let base = join_use_path(prefix, &head);
        for part in split_top(&slice[open + 1..close], ",") {
            if !part.is_empty() {
                expand_use_tree(&base, &part, out);
            }
        }
        return;
    }
    if slice.len() >= 3 && slice[slice.len() - 2].is("as") && slice[slice.len() - 1].is_ident() {
        let tail: String = slice[..slice.len() - 2].iter().map(|t| t.text.as_str()).collect();
        let full = if tail == "self" { prefix.to_owned() } else { join_use_path(prefix, &tail) };
        out.push((full, Some(slice[slice.len() - 1].text.clone())));
        return;
    }
    let tail: String = slice.iter().map(|t| t.text.as_str()).collect();
    if tail == "self" {
        if !prefix.is_empty() {
            out.push((prefix.to_owned(), None));
        }
        return;
    }
    out.push((join_use_path(prefix, &tail), None));
}

fn resolve_use_targets(scope: Option<&str>, raw: &str) -> Vec<String> {
    if let Some(rest) = raw.strip_prefix("crate::") {
        return vec![rest.to_owned()];
    }
    if let Some(rest) = raw.strip_prefix("self::") {
        return match scope {
            Some(p) => vec![format!("{p}::{rest}")],
            None => vec![rest.to_owned()],
        };
    }
    if raw.starts_with("super::") {
        let mut rest = raw;
        let mut cur = scope;
        while let Some(next) = rest.strip_prefix("super::") {
            rest = next;
            cur = cur.and_then(|m| m.rsplit_once("::").map(|(parent, _)| parent));
        }
        return match cur {
            Some(p) => vec![format!("{p}::{rest}")],
            None => vec![rest.to_owned()],
        };
    }
    match scope {
        Some(p) => vec![format!("{p}::{raw}"), raw.to_owned()],
        None => vec![raw.to_owned()],
    }
}

fn copy_assoc_methods(world: &mut World, from_ty: &str, to_ty: &str) {
    let prefix = format!("{from_ty}::");
    let assoc: Vec<(String, Function)> = world
        .functions
        .iter()
        .filter_map(|(k, f)| {
            let suffix = k.strip_prefix(&prefix)?;
            (!suffix.contains("::")).then(|| (format!("{to_ty}::{suffix}"), f.clone()))
        })
        .collect();
    for (k, f) in assoc {
        world.functions.entry(k).or_insert(f);
    }
}

fn apply_uses_items(scope: Option<&str>, entries: &[(String, Option<String>)], world: &mut World) {
    for (raw, alias) in entries {
        for target in resolve_use_targets(scope, raw) {
            if apply_one_use_item(world, scope, &target, alias.as_deref()) {
                break;
            }
        }
    }
}

fn apply_one_use_item(world: &mut World, scope: Option<&str>, target: &str, alias: Option<&str>) -> bool {
    if let Some(mod_path) = target.strip_suffix("::*") {
        let mod_dot = format!("{mod_path}::");
        let mut matched = false;
        let structs: Vec<(String, String)> = world
            .structs
            .keys()
            .filter_map(|k| {
                let rem = k.strip_prefix(&mod_dot)?;
                (!rem.contains("::")).then(|| (k.clone(), rem.to_owned()))
            })
            .collect();
        for (src, rem) in structs {
            let dest = qualify_name(scope, &rem);
            if dest != src {
                let fields = world.structs[&src].clone();
                world.structs.entry(dest.clone()).or_insert(fields);
                let canon = world.canonical(&src).to_owned();
                world.aliases.entry(dest.clone()).or_insert(canon);
                copy_assoc_methods(world, &src, &dest);
            }
            matched = true;
        }
        let enums: Vec<(String, String)> = world
            .enums
            .keys()
            .filter_map(|k| {
                let rem = k.strip_prefix(&mod_dot)?;
                (!rem.contains("::")).then(|| (k.clone(), rem.to_owned()))
            })
            .collect();
        for (src, rem) in enums {
            let dest = qualify_name(scope, &rem);
            if dest != src {
                let vs = world.enums[&src].clone();
                world.enums.entry(dest.clone()).or_insert(vs);
                let canon = world.canonical(&src).to_owned();
                world.aliases.entry(dest.clone()).or_insert(canon);
                copy_assoc_methods(world, &src, &dest);
            }
            matched = true;
        }
        let fns: Vec<(String, String)> = world
            .functions
            .keys()
            .filter_map(|k| {
                let rem = k.strip_prefix(&mod_dot)?;
                (!rem.contains("::")).then(|| (k.clone(), rem.to_owned()))
            })
            .collect();
        for (src, rem) in fns {
            let dest = qualify_name(scope, &rem);
            if dest != src {
                let f = world.functions[&src].clone();
                world.functions.entry(dest).or_insert(f);
            }
            matched = true;
        }
        return matched;
    }
    let short = alias.unwrap_or_else(|| target.rsplit("::").next().unwrap_or(target));
    if short.is_empty() || short == "_" || short == "self" {
        return false;
    }
    let dest = qualify_name(scope, short);
    if dest == target {
        return world.structs.contains_key(target) || world.enums.contains_key(target) || world.functions.contains_key(target);
    }
    let mut matched = false;
    if let Some(fields) = world.structs.get(target).cloned() {
        world.structs.entry(dest.clone()).or_insert(fields);
        let canon = world.canonical(target).to_owned();
        world.aliases.entry(dest.clone()).or_insert(canon);
        copy_assoc_methods(world, target, &dest);
        matched = true;
    }
    if let Some(vs) = world.enums.get(target).cloned() {
        world.enums.entry(dest.clone()).or_insert(vs);
        let canon = world.canonical(target).to_owned();
        world.aliases.entry(dest.clone()).or_insert(canon);
        copy_assoc_methods(world, target, &dest);
        matched = true;
    }
    if let Some(f) = world.functions.get(target).cloned() {
        world.functions.entry(dest).or_insert(f);
        matched = true;
    }
    matched
}

fn copy_assoc_consts(world: &mut World, from_ty: &str, to_ty: &str) {
    let prefix = format!("{from_ty}::");
    let assoc: Vec<(String, Val)> = world
        .constants
        .iter()
        .filter_map(|(k, v)| {
            let suffix = k.strip_prefix(&prefix)?;
            (!suffix.contains("::")).then(|| (format!("{to_ty}::{suffix}"), v.clone()))
        })
        .collect();
    for (k, v) in assoc {
        world.constants.entry(k).or_insert(v);
    }
}

fn apply_uses_consts(uses: &[ScopedUses], world: &mut World) {
    for (scope, entries) in uses {
        let scope = scope.as_deref();
        for (raw, alias) in entries {
            for target in resolve_use_targets(scope, raw) {
                if let Some(mod_path) = target.strip_suffix("::*") {
                    let mod_dot = format!("{mod_path}::");
                    let mut matched = false;
                    let consts: Vec<(String, String)> = world
                        .constants
                        .keys()
                        .filter_map(|k| {
                            let rem = k.strip_prefix(&mod_dot)?;
                            (!rem.contains("::")).then(|| (k.clone(), rem.to_owned()))
                        })
                        .collect();
                    for (src, rem) in consts {
                        let dest = qualify_name(scope, &rem);
                        if dest != src {
                            let v = world.constants[&src].clone();
                            world.constants.entry(dest).or_insert(v);
                        }
                        matched = true;
                    }
                    let types: Vec<(String, String)> = world
                        .structs
                        .keys()
                        .chain(world.enums.keys())
                        .filter_map(|k| {
                            let rem = k.strip_prefix(&mod_dot)?;
                            (!rem.contains("::")).then(|| (k.clone(), rem.to_owned()))
                        })
                        .collect();
                    for (src, rem) in types {
                        let dest = qualify_name(scope, &rem);
                        if dest != src {
                            copy_assoc_consts(world, &src, &dest);
                        }
                    }
                    if matched {
                        break;
                    }
                    continue;
                }
                let short = alias.as_deref().unwrap_or_else(|| target.rsplit("::").next().unwrap_or(&target));
                if short.is_empty() || short == "_" || short == "self" {
                    continue;
                }
                let dest = qualify_name(scope, short);
                let mut matched = false;
                if dest != target {
                    if let Some(v) = world.constants.get(&target).cloned() {
                        world.constants.entry(dest.clone()).or_insert(v);
                        matched = true;
                    }
                    if world.structs.contains_key(&target) || world.enums.contains_key(&target) {
                        copy_assoc_consts(world, &target, &dest);
                        matched = true;
                    }
                }
                if matched {
                    break;
                }
            }
        }
    }
}

/// Populates `world` with types, constants, and functions from `program`, marking functions in
/// `proved` as eligible for modular contract summaries.
pub(super) fn populate_world(program: &Program, selected: &[String], proved: &std::collections::BTreeSet<String>, terms: &mut Terms) -> World {
    let mut world = World::default();
    for item in &program.rust_items {
        let name = item.name.clone().unwrap_or_default();
        match item.keyword.as_str() {
            "enum" => {
                if let Some(v) = variants(&item.body) {
                    world.enums.insert(name, v);
                }
            }
            "struct" => {
                if let (Some(open), Some(close)) = (
                    item.body.iter().position(|t| t.is("{")),
                    item.body.iter().rposition(|t| t.is("}")),
                ) {
                    world.structs.insert(name, typed(crate::messages::named_fields(&item.body[open + 1..close])));
                } else if item.body.last().is_some_and(|t| t.is(";"))
                    && !item.body.iter().any(|t| t.is("("))
                {
                    world.structs.insert(name, Vec::new());
                }
            }
            "fn" => {
                if let Some(mut f) = method_fn(&item.body, None, None) {
                    f.contract = item.contract.clone();
                    f.proved_summary = proved.contains(&name);
                    world.functions.insert(name, f);
                }
            }
            "impl" => {
                let Some((full_ty, open, close)) = inherent_impl_ty(item) else { continue };
                let inner = substitute_self(&item.body[open + 1..close], &path_tokens(&full_ty));
                let Ok(parsed) = crate::parser::parse_linked(inner) else { continue };
                for m in parsed.rust_items {
                    if is_cfg_test(&m.attrs) || m.only == Some(crate::ast::Only::Native) || m.keyword != "fn" {
                        continue;
                    }
                    let Some(fn_name) = m.name else { continue };
                    let qname = format!("{full_ty}::{fn_name}");
                    if let Some(mut f) = method_fn(&m.body, Some(&full_ty), None) {
                        f.contract = m.contract;
                        f.proved_summary = proved.contains(&qname);
                        world.functions.insert(qname, f);
                    }
                }
            }
            _ => {}
        }
    }
    for v in &program.variants {
        let on = terms.bool(selected.contains(&v.name));
        world.constants.insert(v.name.clone(), Val::Bool(on));
    }
    for item in program.rust_items.iter().filter(|i| {
        i.keyword == "const" || (i.keyword == "static" && !i.body.iter().take_while(|t| !t.is(":")).any(|t| t.is("mut")))
    }) {
        let line = item.body.first().map_or(0, |t| t.line);
        let parts = (item.body.iter().position(|t| t.is(":")), item.body.iter().position(|t| t.is("=")));
        let (Some(colon), Some(equals)) = parts else { continue };
        let ty = parse_ty(&render(&item.body[colon + 1..equals]));
        let end = item.body.iter().rposition(|t| t.is(";")).unwrap_or(item.body.len());
        if let Ok(v) = Eval::new(&world, terms, State::default()).typed_tokens(&item.body[equals + 1..end], &ty, line) {
            world.constants.insert(item.name.clone().unwrap_or_default(), v);
        }
    }
    for p in &program.params {
        let ty = parse_ty(&render(&p.ty));
        if let Ok(v) = Eval::new(&world, terms, State::default()).typed_tokens(&p.value, &ty, p.line) {
            world.constants.insert(p.name.clone(), v);
        }
    }
    world
}

/// The variants of an enum, each with its fields.
fn variants(body: &[Token]) -> Option<Vec<Variant>> {
    let all = crate::messages::variants(body).filter(|v| v.len() < 256)?;
    Some(all.into_iter().map(|v| (v.name, typed(v.fields))).collect())
}

fn typed(fields: Vec<(String, Tokens)>) -> Vec<(String, Ty)> {
    fields.into_iter().map(|(name, ty)| (name, parse_ty(&render(&ty)))).collect()
}

/// Every enum in `state` holds one of its variants.
fn genuine(world: &World, terms: &mut Terms, state: &State) -> Vec<T> {
    let mut out = Vec::new();
    let mut e = Eval::new(world, terms, State::default());
    for v in state.globals.values().chain(state.slots.iter().flat_map(|s| s.locals.values())) {
        e.tags(v, &mut out);
    }
    out
}

// In a parameter type, unlike an expression, angle brackets also protect
// commas. Keep Result<T, E> together so parse_ty sees both payload types.
// Comparisons in array lengths or const blocks stay inside their delimiters.
fn parameters(tokens: &[Token]) -> Option<Vec<&[Token]>> {
    let mut groups = 0usize;
    let mut angles = 0usize;
    let mut start = 0;
    let mut params = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => groups += 1,
            ")" | "]" | "}" => groups = groups.checked_sub(1)?,
            "<" if groups == 0 => angles += 1,
            ">" if groups == 0 => angles = angles.checked_sub(1)?,
            ">>" if groups == 0 => angles = angles.checked_sub(2)?,
            "," if groups == 0 && angles == 0 => {
                params.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    params.push(&tokens[start..]);
    (groups == 0 && angles == 0).then_some(params)
}

fn method_fn(body: &[Token], self_ty: Option<&str>, module: Option<String>) -> Option<Function> {
    let fn_pos = body.iter().position(|t| t.is("fn"))?;
    let open = fn_pos + body[fn_pos..].iter().position(|t| t.is("("))?;
    let mut type_params = std::collections::BTreeMap::new();
    let generics = &body[fn_pos + 1..open];
    if let Some(lt) = generics.iter().position(|t| t.is("<")) {
        let gt = generics.iter().rposition(|t| t.is(">"))?;
        let inner = &generics[lt + 1..gt];
        for part in crate::sugar::split_top(inner, ",").iter().filter(|p| !p.is_empty()) {
            let [tname, colon, bound @ ..] = part.as_slice() else { return None };
            if !tname.is_ident() || !colon.is(":") || bound.is_empty() || bound.iter().any(|t| t.is("+") || t.is("<") || t.kind == crate::lexer::Kind::Lifetime) {
                return None;
            }
            type_params.insert(tname.text.clone(), bound.iter().map(|t| t.text.as_str()).collect::<String>());
        }
        if type_params.is_empty() {
            return None;
        }
    }
    let mut depth = 0;
    let close = open
        + body[open..].iter().position(|t| {
            depth += i32::from(t.is("(")) - i32::from(t.is(")"));
            depth == 0
        })?;
    let brace = close + body[close..].iter().position(|t| t.is("{"))?;
    let between = &body[close + 1..brace];
    let ret_slice = if let Some(where_pos) = between.iter().position(|t| t.is("where")) {
        for clause in crate::sugar::split_top(&between[where_pos + 1..], ",").iter().filter(|p| !p.is_empty()) {
            let [tname, colon, bound @ ..] = clause.as_slice() else { return None };
            if !tname.is_ident() || !colon.is(":") || bound.is_empty() || bound.iter().any(|t| t.is("+") || t.is("<") || t.kind == crate::lexer::Kind::Lifetime) {
                return None;
            }
            type_params.insert(tname.text.clone(), bound.iter().map(|t| t.text.as_str()).collect::<String>());
        }
        &between[..where_pos]
    } else {
        between
    };
    let mut params = Vec::new();
    for p in parameters(&body[open + 1..close])?.into_iter().filter(|p| !p.is_empty()) {
        if let Some(colon) = p.iter().position(|t| t.is(":")) {
            if colon == 0 {
                return None;
            }
            let mut ty = &p[colon + 1..];
            let mut by_ref = false;
            while let Some(first) = ty.first() {
                if first.is("&") {
                    ty = &ty[1..];
                    if ty.first().is_some_and(|t| t.kind == crate::lexer::Kind::Lifetime) {
                        ty = &ty[1..];
                    }
                    if ty.first().is_some_and(|t| t.is("mut")) {
                        by_ref = true;
                        ty = &ty[1..];
                    }
                } else if first.is("mut") {
                    ty = &ty[1..];
                } else {
                    break;
                }
            }
            let rendered_ty = render(ty);
            // A shared or mutable primitive slice parameter introduces a fresh length.
            // Do not treat an unsized value or an array as one.
            let parsed = if let Some(bound) = type_params.get(rendered_ty.trim()) {
                Ty::Struct(format!("__trait::{bound}"))
            } else {
                match &p[colon + 1..] {
                    [amp, open, item, close] if amp.is("&") && open.is("[") && close.is("]") => {
                        match parse_ty(&item.text) {
                            elem @ (Ty::Int(..) | Ty::Bool) => Ty::Slice(Box::new(elem)),
                            _ => Ty::Unknown(rendered_ty),
                        }
                    }
                    [amp, mut_kw, open, item, close]
                        if amp.is("&") && mut_kw.is("mut") && open.is("[") && close.is("]") =>
                    {
                        match parse_ty(&item.text) {
                            elem @ (Ty::Int(..) | Ty::Bool) => Ty::Slice(Box::new(elem)),
                            _ => Ty::Unknown(rendered_ty),
                        }
                    }
                    _ => parse_ty(&rendered_ty),
                }
            };
            params.push((p[colon - 1].text.clone(), by_ref, parsed));
        } else {
            let self_ty = self_ty?;
            if p.last().is_some_and(|t| t.is("self")) {
                let has_ref = p.iter().any(|t| t.is("&"));
                let has_mut = p.iter().any(|t| t.is("mut"));
                let by_ref = has_ref && has_mut;
                params.push(("self".to_owned(), by_ref, Ty::Struct(self_ty.to_owned())));
            } else {
                return None;
            }
        }
    }
    let result = match ret_slice.split_first() {
        Some((arrow, ty)) if arrow.is("->") => {
            let rendered = render(ty);
            if let Some(bound) = type_params.get(rendered.trim()) {
                Ty::Struct(format!("__trait::{bound}"))
            } else {
                parse_ty(&rendered)
            }
        }
        _ => Ty::Unit,
    };
    Some(Function {
        params,
        result,
        body: body[brace + 1..body.len() - 1].to_vec(),
        module,
        contract: crate::ast::FnContract::default(),
        proved_summary: false,
        type_params,
    })
}

fn constants(
    setup: &Setup<'_>,
    collected: &Collected,
    world: &mut World,
    terms: &mut Terms,
    stated: &mut Vec<(T, String)>,
    opening: &mut Vec<Site>,
) -> Result<Vec<(String, T, Option<u64>)>> {
    let program = setup.program;
    for v in &program.variants {
        let on = terms.bool(setup.selected.contains(&v.name));
        world.constants.insert(v.name.clone(), Val::Bool(on));
    }
    for _ in 0..2 {
        let mut added = false;
        for decl in &collected.consts {
            if world.constants.contains_key(&decl.name) {
                continue;
            }
            let mut e = Eval::new(world, terms, State::default());
            if decl.module.is_some() {
                e.modules.push(decl.module.clone());
            }
            if let Ok(v) = e.typed_tokens(&decl.value, &decl.ty, decl.line) {
                world.constants.insert(decl.name.clone(), v);
                added = true;
            }
        }
        apply_uses_consts(&collected.uses, world);
        if !added {
            break;
        }
    }
    let mut symbolic = Vec::new();
    for p in &program.params {
        let ty = parse_ty(&render(&p.ty));
        let mut e = Eval::new(world, terms, State::default());
        let given = e.typed_tokens(&p.value, &ty, p.line);
        let pinned = setup.pinned.contains(&p.name) || program.held.contains(&p.name) || !matches!(ty, Ty::Int(..));
        let known = match &given {
            Ok(Val::Int { t, .. }) => e.terms.as_bv(*t),
            _ => None,
        };
        let v = if pinned { given? } else { e.fresh(&ty, &p.name) };
        if let (false, Val::Int { t, .. }) = (pinned, &v) {
            symbolic.push((p.name.clone(), *t, known));
        }
        world.constants.insert(p.name.clone(), v);
    }
    if !setup.unlimited {
        world.limits = limits(program, &symbolic);
    }
    let params: Vec<&str> = program.params.iter().map(|p| p.name.as_str()).collect();
    for c in program.models.iter().filter(|m| m.name.is_none()).flat_map(|m| &m.constraints) {
        let free = named(c);
        let only_params = !free.is_empty() && free.iter().all(|t| params.contains(&t.text.as_str()));
        if only_params {
            let line = c[0].line;
            let mut e = Eval::new(world, terms, State::default());
            let v = e.tokens(c, line)?;
            let t = e.truth(v, line)?;
            let mut inside = std::mem::take(&mut e.sites);
            stated.push((unless(terms, t, &inside), render(c)));
            opening.append(&mut inside);
        }
    }
    let known = |c: &Tokens| named(c).iter().all(|t| params.contains(&t.text.as_str()));
    for m in &program.models {
        for c in m.constraints.iter().filter(|c| known(c) && (m.name.is_some() || named(c).is_empty())) {
            let line = c[0].line;
            let mut e = Eval::new(world, terms, State::default());
            if e.tokens(c, line).is_err() {
                let yes = e.terms.bool(true);
                e.unread(yes, line);
            }
            opening.append(&mut e.sites);
        }
    }
    Ok(symbolic)
}

/// Whether `t` holds at the model's values of the params.
fn met(terms: &Terms, params: &[(String, T, Option<u64>)], t: T) -> bool {
    let mut known: Env = params.iter().filter_map(|(_, t, v)| Some((*t, Value::Word((*v)?)))).collect();
    let mut unknown = false;
    let holds = terms.value(t, &mut known, &mut |_| {
        unknown = true;
        Value::Word(0)
    });
    holds.word() == 1 && !unknown
}

/// The most that each param may be, from constraints that only compare params with literals. Those say so
/// whatever else is evaluated.
fn limits(program: &Program, params: &[(String, T, Option<u64>)]) -> BTreeMap<T, u64> {
    fn parts(e: &Expr, out: &mut Vec<(String, u64)>) -> Option<()> {
        let ExprKind::Binary(op, a, b) = &*e.kind else { return None };
        match (op.as_str(), &*a.kind, &*b.kind) {
            ("&&", ..) => {
                parts(a, out)?;
                parts(b, out)?;
            }
            ("<=" | "==", ExprKind::Name(p), ExprKind::Int(n, _)) | (">=" | "==", ExprKind::Int(n, _), ExprKind::Name(p)) => {
                out.push((p.clone(), u64::try_from(*n).ok()?));
            }
            ("<", ExprKind::Name(p), ExprKind::Int(n, _)) | (">", ExprKind::Int(n, _), ExprKind::Name(p)) => {
                out.push((p.clone(), u64::try_from(*n).ok()?.checked_sub(1)?));
            }
            (">" | ">=" | "!=", ExprKind::Name(_), ExprKind::Int(..)) | ("<" | "<=" | "!=", ExprKind::Int(..), ExprKind::Name(_)) => {}
            _ => return None,
        }
        Some(())
    }
    let unsigned = |p: &str| program.params.iter().any(|q| q.name == p && matches!(parse_ty(&render(&q.ty)), Ty::Int(_, false)));
    let mut out = BTreeMap::new();
    for c in program.models.iter().filter(|m| m.name.is_none()).flat_map(|m| &m.constraints) {
        let mut found = Vec::new();
        let whole = super::syntax::expression(c, 0).ok().and_then(|e| parts(&e, &mut found));
        for (p, n) in found.into_iter().filter(|(p, _)| whole.is_some() && unsigned(p)) {
            if let Some((_, t, _)) = params.iter().find(|(name, ..)| *name == p) {
                let most = out.entry(*t).or_insert(n);
                *most = n.min(*most);
            }
        }
    }
    out
}

/// `holds`, or one of `sites` ends the run before that is known.
fn unless(terms: &mut Terms, holds: T, sites: &[Site]) -> T {
    let mut any: Vec<T> = sites.iter().map(|s| s.when).collect();
    any.push(holds);
    terms.or(&any)
}

fn slots(world: &World, terms: &mut Terms, shape: &mut Vec<T>) -> Vec<Slot> {
    let mut out: Vec<Slot> = Vec::new();
    for (set, p) in world.procs.iter().enumerate() {
        let pc = terms.bv(16, 0);
        if !p.symbolic {
            let (lo, hi) = (terms.as_bv(p.lo).unwrap(), terms.as_bv(p.hi).unwrap());
            for n in lo..hi {
                out.push(Slot { set, index: terms.bv(64, n), exists: terms.bool(true), pc, locals: Vals::new() });
            }
            continue;
        }
        let first = out.len();
        for k in 0..REPRESENTATIVES {
            let me = world.me.as_ref().filter(|(_, mine)| k + 1 == REPRESENTATIVES && mine.contains(&p.name)).map(|me| me.0);
            let index = me.unwrap_or_else(|| terms.fresh(&format!("{} index {}", p.name, k), Sort::Scalar(Scalar::Bv(64))));
            let exists = terms.fresh(&format!("{} exists {}", p.name, k), super::term::BOOL);
            let (above, below) = (terms.cmp("bvule", p.lo, index), terms.cmp("bvult", index, p.hi));
            let mut facts = vec![above, below];
            for other in &out[first..] {
                let same = terms.eq(other.index, index);
                let apart = terms.not(same);
                facts.push(terms.implies(other.exists, apart));
            }
            let facts = terms.and(&facts);
            shape.push(terms.implies(exists, facts));
            if me.is_some() {
                shape.push(exists);
            }
            out.push(Slot { set, index, exists, pc, locals: Vals::new() });
        }
    }
    out
}

type Opening = (State, Vec<Site>, bool);

fn initial(
    program: &Program,
    world: &World,
    terms: &mut Terms,
    types: &[BTreeMap<String, Ty>],
    tallied: &[String],
    shape: &mut Vec<T>,
    witnesses: bool,
) -> Result<Opening> {
    let slots = slots(world, terms, shape);
    let mut e = Eval::new(world, terms, State { globals: Vals::new(), slots });
    let claimed_owners: BTreeSet<String> = program
        .invariants
        .iter()
        .chain(&program.lemmas)
        .chain(&program.transitions)
        .flat_map(|c| c.expr.iter())
        .chain(program.properties.iter().flat_map(|p| p.formula.goal().iter()))
        .chain(program.overtakes.iter().flat_map(|o| o.parts()).flatten())
        .filter(|t| t.is_ident() && t.text.ends_with("__owner"))
        .map(|t| t.text.clone())
        .collect();
    for s in &program.shared {
        let ty = match &s.kind {
            SharedKind::Mutex { inner, len: Some(len) } => Ty::Array(Box::new(parse_ty(&render(inner))), render(len)),
            SharedKind::Mutex { inner, len: None } => parse_ty(&render(inner)),
            SharedKind::Atomic { prim } => parse_ty(prim),
            SharedKind::AtomicArray { prim, len } => Ty::Array(Box::new(parse_ty(prim)), render(len)),
        };
        if world.weak.contains(&s.name) {
            if e.typed_tokens(&s.init, &ty, s.line).is_err() {
                let yes = e.terms.bool(true);
                e.unread(yes, s.line);
            }
            continue;
        }
        let v = e.typed_tokens(&s.init, &ty, s.line)?;
        e.state.globals.insert(s.name.clone(), v);
        if let SharedKind::Mutex { len, .. } = &s.kind {
            let ty = len.as_ref().map_or(Ty::Bool, |len| Ty::Array(Box::new(Ty::Bool), render(len)));
            match e.zero(&ty, &s.name) {
                Val::Array(each) => {
                    let each = each.into_iter().enumerate().map(|(k, v)| (held(&element(&s.name, k)), v));
                    e.state.globals.extend(each);
                }
                v @ (Val::Bool(_) | Val::Words { .. }) => drop(e.state.globals.insert(held(&s.name), v)),
                _ => return refuse(s.line, format!("the number of locks in `{}`", s.name)),
            }
            let owner_name = format!("{}__owner", s.name);
            if claimed_owners.contains(&owner_name) {
                let opt_ty = Ty::Option(Box::new(Ty::Int(64, false)));
                let owner_ty = len.as_ref().map_or(opt_ty.clone(), |len| Ty::Array(Box::new(opt_ty), render(len)));
                let owner_init = e.zero(&owner_ty, &owner_name);
                e.state.globals.insert(owner_name, owner_init);
            }
        }
    }
    world.mail.open(world, e.terms, &mut e.state);
    let claimed_aux: BTreeSet<String> = program
        .invariants
        .iter()
        .chain(&program.lemmas)
        .chain(&program.transitions)
        .flat_map(|c| c.expr.iter())
        .chain(program.properties.iter().flat_map(|p| p.formula.goal().iter()))
        .chain(program.overtakes.iter().flat_map(|o| o.parts()).flatten())
        .filter(|t| t.is_ident())
        .map(|t| t.text.clone())
        .collect();
    for a in program.auxes.iter().filter(|a| !world.sets.derived.contains_key(&a.name)) {
        let ty = parse_ty(&render(&a.ty));
        if matches!(ty, Ty::Slice(_)) && !claimed_aux.contains(&a.name) {
            if e.typed_tokens(&a.init, &ty, a.line).is_err() {
                let yes = e.terms.bool(true);
                e.unread(yes, a.line);
            }
            e.state.globals.insert(a.name.clone(), Val::Opaque(format!("unclaimed aux Vec `{}`", a.name)));
            continue;
        }
        let init_res = match &ty {
            Ty::Struct(s) if world.monitors.contains_key(s) => e.init_monitor(s, &world.monitors[s], a.line),
            _ => e.typed_tokens(&a.init, &ty, a.line),
        };
        let mut v = init_res.unwrap_or_else(|r| {
            let yes = e.terms.bool(true);
            e.unread(yes, a.line);
            Val::Opaque(format!("`{}`, which starts as {}", a.name, r.what))
        });
        if let Val::Set { name, .. } = &mut v {
            name.clone_from(&a.name);
        }
        e.state.globals.insert(a.name.clone(), v);
    }
    for a in program.auxes.iter().filter(|a| world.sets.derived.contains_key(&a.name)) {
        if !e.starts_empty(&a.name, &a.init, a.line)? {
            return refuse(a.line, format!("`{}`, which does not start as what the steps make it", a.name));
        }
    }
    let (sites, drawn) = (std::mem::take(&mut e.sites), e.drawn);
    for k in 0..e.state.slots.len() {
        let set = e.state.slots[k].set;
        for (name, ty) in &types[set] {
            let v = e.zero(ty, name);
            e.state.slots[k].locals.insert(name.clone(), v);
        }
        let index = e.state.slots[k].index;
        if let Some((var, _, _)) = &program.procs[set].index {
            e.state.slots[k].locals.insert(var.clone(), Val::Int { signed: false, t: index });
        }
        if witnesses {
            e.state.slots[k].locals.insert(witness::INDEX.into(), Val::Int { signed: false, t: index });
        }
        for name in tallied {
            let Val::Int { signed, t } = e.state.globals[name] else { continue };
            let w = e.terms.width(t);
            let zero = e.terms.bv(w, 0);
            e.state.slots[k].locals.insert(tally(name), Val::Int { signed, t: zero });
        }
    }
    Ok((e.state, sites, drawn))
}

pub fn held(lock: &str) -> String {
    format!("{lock} is locked")
}

pub fn element(array: &str, at: usize) -> String {
    format!("{array}[{at}]")
}

/// Which words say who has the locks of one mutex or array.
pub enum Locks {
    One(T),
    Each(Vec<T>),
    Long { words: T, len: T },
}

impl Locks {
    pub fn of(state: &State, lock: &str) -> Option<Locks> {
        match state.globals.get(&held(lock)) {
            Some(Val::Bool(t)) => return Some(Locks::One(*t)),
            Some(Val::Words { len, words, .. }) => return Some(Locks::Long { words: *words, len: *len }),
            _ => {}
        }
        let each: Vec<T> = (0..)
            .map_while(|k| match state.globals.get(&held(&element(lock, k))) {
                Some(Val::Bool(t)) => Some(*t),
                _ => None,
            })
            .collect();
        if each.is_empty() { None } else { Some(Locks::Each(each)) }
    }

    /// Whether some process has the lock at `at`. Nobody has one that is out of range.
    pub fn taken(&self, terms: &mut Terms, at: Option<T>) -> Option<T> {
        Some(match (self, at) {
            (Locks::One(t), None) => *t,
            (Locks::Each(each), Some(at)) => {
                let any: Vec<T> = each.iter().enumerate().map(|(k, t)| {
                    let k = terms.bv(64, k as u64);
                    let here = terms.eq(at, k);
                    terms.and(&[here, *t])
                }).collect();
                terms.or(&any)
            }
            (Locks::Long { words, len }, Some(at)) => {
                let (inside, t) = (terms.cmp("bvult", at, *len), terms.select(*words, at));
                terms.and(&[inside, t])
            }
            _ => return None,
        })
    }

    pub fn inside(&self, terms: &mut Terms, at: T) -> T {
        let len = match self {
            Locks::One(_) => terms.bv(64, 1),
            Locks::Each(each) => terms.bv(64, each.len() as u64),
            Locks::Long { len, .. } => *len,
        };
        terms.cmp("bvult", at, len)
    }
}

/// Takes the lock that `guard` names, or frees it.
/// Releases the lock, and forgets which one of an array it was.
fn release(e: &mut Eval<'_>, guard: &Guard) -> Result<()> {
    give(e, guard, false, 0)?;
    match &guard.at {
        Some(at) => e.set_local(at, Val::lit(0), 0),
        None => Ok(()),
    }
}

fn give(e: &mut Eval<'_>, guard: &Guard, taken: bool, line: u32) -> Result<()> {
    let to = e.terms.bool(taken);
    let at = e.place_of(guard, line)?;
    match (Locks::of(&e.state, &guard.lock), at) {
        (Some(Locks::One(_)), None) => drop(e.state.globals.insert(held(&guard.lock), Val::Bool(to))),
        (Some(Locks::Each(each)), Some(at)) => {
            for (k, was) in each.into_iter().enumerate() {
                let n = e.terms.bv(64, k as u64);
                let here = e.terms.eq(at, n);
                let now = e.terms.ite(here, to, was);
                e.state.globals.insert(held(&element(&guard.lock, k)), Val::Bool(now));
            }
        }
        (Some(Locks::Long { words, len }), Some(at)) => {
            let words = e.terms.store(words, at, to);
            e.state.globals.insert(held(&guard.lock), Val::Words { elem: Ty::Bool, len, words });
        }
        _ => return refuse(line, format!("the lock `{}`", guard.lock)),
    }
    let owner_name = format!("{}__owner", guard.lock);
    if let Some(prev_owner) = e.state.globals.get(&owner_name).cloned() {
        let pid_val = if taken {
            e.current_actor_pid().unwrap_or_else(|| e.terms.bv(64, 0))
        } else {
            e.terms.bv(64, 0)
        };
        let new_owner = Val::Option {
            some: to,
            inner: Box::new(Val::Int { signed: false, t: pid_val }),
        };
        match (prev_owner, at) {
            (Val::Option { .. }, None) => {
                e.state.globals.insert(owner_name, new_owner);
            }
            (Val::Array(each), Some(at)) => {
                let mut updated = Vec::with_capacity(each.len());
                for (k, was) in each.into_iter().enumerate() {
                    let n = e.terms.bv(64, k as u64);
                    let here = e.terms.eq(at, n);
                    updated.push(e.merge(here, new_owner.clone(), was, line)?);
                }
                e.state.globals.insert(owner_name, Val::Array(updated));
            }
            _ => {}
        }
    }
    Ok(())
}

/// A state about which nothing is known, in the shape of the initial one.
fn arbitrary(
    program: &Program,
    world: &World,
    terms: &mut Terms,
    types: &[BTreeMap<String, Ty>],
    tallied: &[String],
    quotas: &[witness::Quota],
    init: &State,
) -> Result<State> {
    let mut e = Eval::new(world, terms, State::default());
    let mut state = init.clone();
    let like = |e: &mut Eval<'_>, v: &Val, name: &str| -> Val { blank(e, v, name) };
    for (name, v) in &init.globals {
        let v = like(&mut e, v, name);
        state.globals.insert(name.clone(), v);
    }
    for slot in &mut state.slots {
        let proc = &program.procs[slot.set];
        let who = match (&proc.index, e.terms.as_bv(slot.index)) {
            (None, _) => proc.name.clone(),
            (Some(_), Some(n)) => format!("{}[{n}]", proc.name),
            (Some(_), None) => format!("{} #{}", proc.name, e.terms.name_of(slot.index).and_then(|n| n.chars().last()).unwrap_or('?')),
        };
        slot.pc = e.terms.fresh(&format!("{who} is at"), Sort::Scalar(Scalar::Bv(16)));
        for (name, ty) in &types[slot.set] {
            if proc.index.as_ref().is_some_and(|(var, _, _)| var == name) {
                continue;
            }
            let v = e.fresh(ty, &format!("{who}.{name}"));
            slot.locals.insert(name.clone(), v);
        }
        for name in tallied {
            let v = like(&mut e, &init.globals[name], &format!("{who} added to {name}"));
            slot.locals.insert(tally(name), v);
        }
        for q in quotas {
            if slot.set == q.set {
                let key = q.added();
                if let Some(v) = slot.locals.get(&key).cloned() {
                    let fresh = like(&mut e, &v, &format!("{who}.{key}"));
                    slot.locals.insert(key, fresh);
                }
            }
        }
    }
    Ok(state)
}

fn blank(e: &mut Eval<'_>, v: &Val, name: &str) -> Val {
    match v {
        Val::Bool(t) => {
            let sort = e.terms.sort(*t);
            Val::Bool(e.terms.fresh(name, sort))
        }
        Val::Int { signed, t } => {
            let sort = e.terms.sort(*t);
            Val::Int { signed: *signed, t: e.terms.fresh(name, sort) }
        }
        Val::MathInt(_) => Val::MathInt(e.terms.fresh(name, super::term::INT)),
        Val::Struct(kind, fields) => {
            Val::Struct(kind.clone(), fields.iter().map(|(f, v)| (f.clone(), blank(e, v, &format!("{name}.{f}")))).collect())
        }
        Val::Array(parts) => Val::Array(parts.iter().enumerate().map(|(k, v)| blank(e, v, &format!("{name}[{k}]"))).collect()),
        Val::Tuple(parts) => Val::Tuple(parts.iter().enumerate().map(|(k, v)| blank(e, v, &format!("{name}.{k}"))).collect()),
        Val::Words { elem, len, words } => {
            let sort = e.terms.sort(*words);
            Val::Words { elem: elem.clone(), len: *len, words: e.terms.fresh(name, sort) }
        }
        Val::Slice { elem, words, .. } => {
            let sort = e.terms.sort(*words);
            Val::Slice {
                elem: elem.clone(),
                len: e.terms.fresh(&format!("{name}.len()"), super::term::Sort::Scalar(super::term::Scalar::Bv(64))),
                words: e.terms.fresh(name, sort),
            }
        }
        Val::Option { inner, .. } => {
            let some = e.terms.fresh(&format!("{name}.is_some()"), super::term::BOOL);
            Val::Option { some, inner: Box::new(blank(e, inner, &format!("{name}.unwrap()"))) }
        }
        Val::Map(t) => {
            let sort = e.terms.sort(*t);
            Val::Map(e.terms.fresh(name, sort))
        }
        Val::Set { key, .. } => e.fresh(&Ty::Set(Box::new(key.clone())), name),
        Val::Enum { name: ty, .. } => e.fresh(&Ty::Struct(ty.clone()), name),
        Val::Pid { .. } => e.fresh(&Ty::Pid, name),
        Val::Unit => Val::Unit,
        Val::Opaque(what) => Val::Opaque(what.clone()),
        other => Val::Opaque(format!("the value `{other:?}` of `{name}`")),
    }
}

struct Run<'r, 'a> {
    world: &'r World,
    locations: &'r [Location<'a>],
    late: &'r Late<'a>,
    types: &'r BTreeMap<String, Ty>,
    tallied: &'r [String],
    witnesses: &'r Witnesses,
    index_var: Option<&'r String>,
    promise: Option<&'r super::response::Promise>,
    /// The bypass bounds, whose counts every step keeps.
    overtakes: &'r [crate::ast::Overtake],
    liveness: bool,
    slot: usize,
    /// The process is `idle`: each of its steps is a tick of the model clock.
    idle: bool,
}

/// The count of a bypass bound after a step from `state` to `next`, as [`crate::ast::Overtake`] says and the
/// explorer's steps keep it.
fn overtaken(world: &World, terms: &mut Terms, over: &crate::ast::Overtake, state: &State, next: &mut State) -> Result<()> {
    let holds = |terms: &mut Terms, state: &State, tokens: &Tokens| -> Result<T> {
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.tokens(tokens, over.line)?;
        let holds = e.truth(v, over.line)?;
        let fails: Vec<T> = e.sites.iter().chain(&e.risks).map(|s| s.when).collect();
        if e.drawn || fails.iter().any(|t| e.terms.as_bool(*t) != Some(false)) {
            return refuse(over.line, format!("the bypass bound `{}`, whose predicates' evaluation may fail", over.name));
        }
        Ok(holds)
    };
    let (Some(Val::Int { t: count, .. }), Some(Val::Bool(on))) = (state.globals.get(&over.count()), state.globals.get(&over.on())) else {
        return refuse(over.line, format!("the bypass bound `{}`, whose count the state does not hold", over.name));
    };
    let (count, on) = (*count, *on);
    let (w0, d0, e0) = (holds(terms, state, &over.waits)?, holds(terms, state, &over.until)?, holds(terms, state, &over.by)?);
    let (w1, d1, e1) = (holds(terms, next, &over.waits)?, holds(terms, next, &over.until)?, holds(terms, next, &over.by)?);
    let most = {
        let mut e = Eval::new(world, terms, next.clone());
        match e.typed_tokens(&over.most, &Ty::Int(64, false), over.line)? {
            Val::Int { t, .. } => t,
            _ => return refuse(over.line, format!("the bound of `{}`, which is not a number", over.name)),
        }
    };
    let not_d0 = terms.not(d0);
    let fresh = terms.and(&[w0, not_d0]);
    let waiting = terms.or(&[on, fresh]);
    let (not_e0, not_d1) = (terms.not(e0), terms.not(d1));
    let room = terms.cmp("bvule", count, most);
    let rises = terms.and(&[waiting, not_e0, e1, room]);
    let one = terms.bv(64, 1);
    let more = terms.bin("bvadd", count, one);
    let kept = terms.ite(rises, more, count);
    let not_waiting = terms.not(waiting);
    let ends = terms.or(&[d1, not_waiting]);
    let zero = terms.bv(64, 0);
    let count = terms.ite(ends, zero, kept);
    let still = terms.or(&[waiting, w1]);
    let on = terms.and(&[not_d1, still]);
    next.globals.insert(over.count(), Val::Int { signed: false, t: count });
    next.globals.insert(over.on(), Val::Bool(on));
    Ok(())
}

struct Path {
    at: usize,
    when: Vec<T>,
    state: State,
    /// The effects that wait until the step is over.
    late: Vec<Left>,
    /// For each location, how often the path got there, and after how many branches that depend on
    /// the state it first did.
    visits: BTreeMap<usize, (usize, usize)>,
}

impl Run<'_, '_> {
    fn transition(&self, terms: &mut Terms, state: &State, from: usize) -> Result<(Option<Transition>, Stop)> {
        let mut e = Eval::new(self.world, terms, state.clone());
        e.me = Some(self.slot);
        let here = e.terms.bv(16, from as u64);
        let mover = &state.slots[self.slot];
        let base = vec![mover.exists, e.terms.eq(mover.pc, here)];
        e.state.slots[self.slot].pc = here;
        let location = &self.locations[from];
        e.guards.clone_from(&location.guards);
        let mut when = Vec::new();
        if from == 0 {
            if let Some((starter, places)) = &self.world.procs[mover.set].gate {
                // A started process takes its first step once its starter has run the `start`.
                if let Some(k) = state.slots.iter().position(|s| s.set == *starter) {
                    let pc = state.slots[k].pc;
                    let at: Vec<T> = places.iter().map(|n| { let n = e.terms.bv(16, *n); e.terms.eq(pc, n) }).collect();
                    when.push(e.terms.or(&at));
                }
            }
        }
        let working = self.enter(&mut e, location)?;
        e.facts.extend(working);
        let arrival = self.head(&mut e, location, &mut when)?;
        let waits_unseen = self.waits_unseen(location);
        let enabled = if waits_unseen { e.terms.bool(false) } else { e.terms.and(&when) };
        let mut relies = false;
        let arrives = when.clone();
        if e.terms.as_bool(e.assumed) != Some(true) {
            relies = true;
            when.push(e.assumed);
            e.assumed = e.terms.bool(true);
        }
        let locked = match &location.head {
            Head::Lock { .. } => {
                let guard = location.guards.last().expect("a lock step names its lock");
                let now = std::mem::replace(&mut e.state, state.clone());
                let taken = e.taken(guard, location.line)?;
                e.state = now;
                taken
            }
            _ => e.terms.bool(false),
        };
        let mut pending = vec![Path { at: from, when, state: std::mem::take(&mut e.state), late: Vec::new(), visits: BTreeMap::new() }];
        let mut ended: Vec<(Vec<T>, State)> = Vec::new();
        let mut seen = 0;
        while let Some(mut path) = pending.pop() {
            seen += 1;
            if seen > PATHS {
                return refuse(location.line, "a step with too many paths");
            }
            let l = &self.locations[path.at];
            if let Some(head) = l.restarts {
                path.visits.remove(&head);
            }
            let open = path.when.len();
            let (visits, first) = path.visits.entry(path.at).or_insert((0, open));
            *visits += 1;
            if l.turns.is_some_and(|most| *visits > most) {
                // Past the last turn of a loop over literals: its variable, which starts in its range
                // and goes up by one each turn, would have left the range.
                continue;
            }
            if l.turns.is_none() && *visits > l.patience && *first != open || *visits > REPEATS {
                return refuse(l.line, "a loop that can repeat without an interleaving point");
            }
            e.state = path.state;
            e.guards.clone_from(&l.guards);
            e.path.clone_from(&path.when);
            let saved_assumed = e.assumed;
            e.assumed = e.terms.bool(true);
            self.enter(&mut e, l)?;
            for code in &l.code {
                self.code(&mut e, code, &mut path.late)?;
            }
            if e.terms.as_bool(e.assumed) != Some(true) {
                relies = true;
                path.when.push(e.assumed);
            }
            e.assumed = saved_assumed;
            let left = path.late;
            let mut arrive = |e: &mut Eval<'_>, to: usize, when: Vec<T>, state: State, visits: BTreeMap<usize, (usize, usize)>| -> Result<()> {
                if to == self.locations.len() || self.locations[to].boundary || self.locations[to].cut {
                    let mut state = state;
                    let no = e.terms.bool(false);
                    let next = Some(to).filter(|to| *to < self.locations.len());
                    let to = self.late.ends(no, &mut state.slots[self.slot].locals, next, &left, l.line)?.unwrap_or(self.locations.len());
                    if self.locations.get(to).is_some_and(|l| l.cut) {
                        return refuse(l.line, "a step to a place that the selected variants seemed to leave out");
                    }
                    state.slots[self.slot].pc = e.terms.bv(16, to as u64);
                    ended.push((when, state));
                } else {
                    pending.push(Path { at: to, when, state, late: left.clone(), visits });
                }
                Ok(())
            };
            match &l.term {
                Term::Open => return refuse(l.line, "a path with no end"),
                Term::Done => {
                    let state = std::mem::take(&mut e.state);
                    arrive(&mut e, self.locations.len(), path.when, state, path.visits)?;
                }
                Term::Goto(to) => {
                    let state = std::mem::take(&mut e.state);
                    arrive(&mut e, *to, path.when, state, path.visits)?;
                }
                Term::Branch(cond, yes, no) => {
                    let v = e.tokens(cond, l.line)?;
                    let cond = e.truth(v, l.line)?;
                    let state = std::mem::take(&mut e.state);
                    let not = e.terms.not(cond);
                    for (cond, to) in [(cond, *yes), (not, *no)] {
                        if e.terms.as_bool(cond) == Some(false) {
                            continue;
                        }
                        let mut when = path.when.clone();
                        if e.terms.as_bool(cond).is_none() {
                            when.push(cond);
                        }
                        arrive(&mut e, to, when, state.clone(), path.visits.clone())?;
                    }
                }
            }
        }
        let mut merged: Option<(T, State)> = None;
        for (when, state) in ended {
            let guard = e.terms.and(&when);
            if e.terms.as_bool(guard) == Some(false) {
                continue;
            }
            merged = Some(match merged {
                None => (guard, state),
                Some((before, other)) => {
                    let state = e.merge_state(guard, state, other, location.line)?;
                    (e.terms.or(&[before, guard]), state)
                }
            });
        }
        let stop = Stop { slot: self.slot, from, here: base.clone(), enabled, waits_unseen, locked, facts: e.facts.clone(), sites: e.sites.clone(), drawn: e.drawn };
        let Some((guard, mut next)) = merged else { return Ok((None, stop)) };
        let tallied = self.witnesses.step(self.world, e.terms, state, &mut next, self.slot, from, self.takes(from).as_deref());
        if let (Some(promise), Val::Int { t: before, .. }) = (self.promise, state.globals.get(LATE).unwrap_or(&Val::Unit)) {
            let late = promise.late(self.world, e.terms, &next, Some(*before), self.idle && self.locations[from].text != "start")?;
            next.globals.insert(LATE.to_owned(), Val::Int { signed: false, t: late });
        }
        for over in self.overtakes {
            overtaken(self.world, e.terms, over, state, &mut next)?;
        }
        let moved = next.slots.iter().zip(&state.slots).any(|(a, b)| self.fixed(a) != self.fixed(b));
        if moved {
            return refuse(location.line, "a write to the process index");
        }
        let (was, is) = (&state.slots[self.slot].locals, &next.slots[self.slot].locals);
        let lost = state.globals.iter().filter_map(|(name, v)| Some((name, v, next.globals.get(name)?)));
        let mut lost = lost.chain(was.iter().filter_map(|(name, v)| Some((name, v, is.get(name)?))));
        if let Some((name, ..)) = lost.find(|(_, before, after)| untyped(before, after)) {
            return refuse(location.line, format!("the value that this step gives to `{name}`, whose type is not known"));
        }
        let bare = relies.then(|| base.iter().chain(&arrives).chain(&e.facts).copied().collect());
        let mut when = base;
        when.push(guard);
        when.append(&mut e.facts);
        Ok((Some(Transition { slot: self.slot, from, when, room: e.room, bare, next, sites: e.sites, drawn: e.drawn, arrival, tallied, choices: e.choices, quiet: e.quiet, largest_subterm: e.largest_subterm }), stop))
    }

    /// A wait for a value that the engine does not track.
    fn waits_unseen(&self, l: &Location<'_>) -> bool {
        matches!(&l.head, Head::Op(Op::Load { until: Some(_), place, .. }, _) if self.world.weak.contains(&place.name))
    }

    /// The word whose value the step from `from` takes for itself, as a ticket is taken.
    fn takes(&self, from: usize) -> Option<String> {
        match &self.locations[from].head {
            Head::Op(Op::Fetch { place, .. }, _) if place.index.is_none() => Some(place.name.clone()),
            Head::Op(op @ Op::Cas { place, .. }, _) if self.liveness && place.index.is_none() && witness::cas_inc_local(op).is_some() => Some(place.name.clone()),
            _ => None,
        }
    }

    fn fixed(&self, slot: &Slot) -> Option<T> {
        match slot.locals.get(self.index_var?) {
            Some(Val::Int { t, .. }) => Some(*t),
            _ => None,
        }
    }

    /// Binds the names that the arms around `l` give to the messages they took. Returns that the
    /// process has each of these messages and that it matches its arm, which holds wherever a step
    /// starts, since only the choice of an arm leads there and the message stays until the arm ends.
    fn enter(&self, e: &mut Eval<'_>, l: &Location<'_>) -> Result<Vec<T>> {
        let mut out = Vec::new();
        e.scopes = vec![Vals::new()];
        for (id, arm) in &l.arms {
            let Some((has, from, message)) = self.kept(e, *id) else { continue };
            let (fits, bound) = e.takes((&arm.pattern, arm.from.as_deref(), None), &from, &message, arm.line)?;
            e.scopes.push(bound);
            out.extend([has, fits]);
        }
        e.scopes.push(Vals::new());
        Ok(out)
    }

    /// The message that a `receive` with interleaving points in its arms holds.
    fn kept(&self, e: &Eval<'_>, id: usize) -> Option<(T, Val, Val)> {
        let v = e.state.slots[self.slot].locals.get(&format!("{}{id}", super::mail::KEPT))?;
        let Val::Option { some, inner } = v else { return None };
        let Val::Tuple(parts) = &**inner else { return None };
        Some((*some, parts[0].clone(), parts[1].clone()))
    }

    fn head(&self, e: &mut Eval<'_>, l: &Location<'_>, when: &mut Vec<T>) -> Result<Option<Arrival>> {
        if let Head::Receive { defers, timeout } = &l.head {
            return e.receive(defers, *timeout, l.line, when).map(Some);
        }
        self.operate(e, l, when).map(|()| None)
    }

    fn operate(&self, e: &mut Eval<'_>, l: &Location<'_>, when: &mut Vec<T>) -> Result<()> {
        let line = l.line;
        match &l.head {
            Head::None | Head::Receive { .. } => Ok(()),
            Head::Lock { until } => {
                let guard = l.guards.last().expect("a lock step names its lock");
                if let Some(at) = e.place_of(guard, line)? {
                    let inside = Locks::of(&e.state, &guard.lock).map(|all| all.inside(e.terms, at));
                    e.require(inside.expect("sema checked the lock"), line);
                }
                let taken = e.taken(guard, line)?;
                when.push(e.terms.not(taken));
                e.path.clone_from(when);
                if let Some(until) = until {
                    let v = e.tokens(until, line)?;
                    when.push(e.truth(v, line)?);
                    e.path.clone_from(when);
                }
                give(e, guard, true, line)
            }
            Head::Op(op, target) => {
                let out = self.op(e, op, line, when)?;
                match target {
                    Some(target) => e.set_local(target, out, line),
                    None => Ok(()),
                }
            }
        }
    }

    fn op(&self, e: &mut Eval<'_>, op: &Op, line: u32, when: &mut Vec<T>) -> Result<Val> {
        let Some(place) = op.place() else { return Ok(Val::Unit) };
        let index = match &place.index {
            Some(index) => Some(e.tokens(index, line)?),
            None => None,
        };
        let weak = self.world.weak.contains(&place.name);
        let operand = |e: &mut Eval<'_>, tokens: &Tokens, like: &Val| e.beside(&super::syntax::expression(tokens, line)?, Some(like), false);
        if weak {
            return self.unordered(e, op, place, line, when);
        }
        let current = {
            let base = e.state.globals[&place.name].clone();
            match &index {
                Some(index) => e.index(base, index.clone(), line)?,
                None => base,
            }
        };
        let write = |e: &mut Eval<'_>, v: Val| -> Result<()> {
            let v = like(e, &current, v, line)?;
            let name = &place.name;
            let new = match (&index, e.state.globals[name].clone()) {
                (None, _) => v,
                (Some(index), base) => replaced(e, base, index.clone(), v, line)?,
            };
            e.state.globals.insert(name.clone(), new);
            Ok(())
        };
        match op {
            Op::Load { until, .. } => {
                if let Some((name, cond)) = until {
                    let closure = crate::sugar::toks(&format!("(0..1).all(|{name}| {{ {} }})", render(cond)), line);
                    let v = satisfied(e, &closure, name, current.clone(), line)?;
                    when.push(v);
                    e.path.clone_from(when);
                }
                Ok(current)
            }
            Op::Store { value, .. } => {
                let v = operand(e, value, &current)?;
                write(e, v)?;
                Ok(Val::Unit)
            }
            Op::Swap { value, .. } => {
                let v = operand(e, value, &current)?;
                write(e, v)?;
                Ok(current)
            }
            Op::Fetch { kind, value, .. } => {
                let v = operand(e, value, &current)?;
                let v = like(e, &current, v, line)?;
                let symbol = match kind {
                    FetchOp::Add => "+",
                    FetchOp::Sub => "-",
                    FetchOp::And => "&",
                    FetchOp::Or => "|",
                    FetchOp::Xor => "^",
                };
                let new = e.binary(symbol, current.clone(), v.clone(), line)?;
                write(e, new)?;
                if self.tallied.contains(&place.name) {
                    let ledger = tally(&place.name);
                    let slot = &e.state.slots[self.slot];
                    let (Val::Int { signed, t }, Val::Int { t: v, .. }) = (slot.locals[&ledger].clone(), v) else { unreachable!() };
                    let t = e.terms.bin(if *kind == FetchOp::Add { "bvadd" } else { "bvsub" }, t, v);
                    e.state.slots[self.slot].locals.insert(ledger, Val::Int { signed, t });
                }
                Ok(current)
            }
            Op::Cas { weak, old, new, .. } => {
                let (old, new) = (operand(e, old, &current)?, operand(e, new, &current)?);
                let old = like(e, &current, old, line)?;
                let mut hit = e.equal(current.clone(), old.clone(), line)?;
                if *weak {
                    let spared = e.terms.fresh("the weak cas does not fail spuriously", super::term::BOOL);
                    hit = e.terms.and(&[hit, spared]);
                }
                let new = like(e, &current, new, line)?;
                let kept = e.merge(hit, new, current.clone(), line)?;
                write(e, kept)?;
                if self.liveness && self.tallied.contains(&place.name) && witness::cas_inc_local(op).is_some() {
                    let ledger = tally(&place.name);
                    let slot = &e.state.slots[self.slot];
                    if let Val::Int { signed, t } = slot.locals[&ledger].clone() {
                        let one = e.terms.bv(e.terms.width(t), 1);
                        let bumped = e.terms.bin("bvadd", t, one);
                        let next_t = e.terms.ite(hit, bumped, t);
                        e.state.slots[self.slot].locals.insert(ledger, Val::Int { signed, t: next_t });
                    }
                }
                Ok(Val::Result { ok: hit, good: Box::new(old), bad: Box::new(current) })
            }
            Op::Fence { .. } | Op::Choose(_) => Ok(Val::Unit),
        }
    }

    /// An access to a location that some access reaches with a weaker ordering. Its loads may
    /// return anything, which covers every behavior of every memory model.
    fn unordered(&self, e: &mut Eval<'_>, op: &Op, place: &Place, line: u32, when: &mut Vec<T>) -> Result<Val> {
        let Some(ty) = self.weak_types(place) else { return refuse(line, format!("the type of `{}`", place.name)) };
        let any = |e: &mut Eval<'_>| e.fresh(&ty, &format!("some value of {}", place.name));
        match op {
            Op::Load { until, .. } => {
                let v = any(e);
                if let Some((name, cond)) = until {
                    let closure = crate::sugar::toks(&format!("(0..1).all(|{name}| {{ {} }})", render(cond)), line);
                    let holds = satisfied(e, &closure, name, v.clone(), line)?;
                    when.push(holds);
                    e.path.clone_from(when);
                }
                Ok(v)
            }
            Op::Store { value, .. } => {
                e.tokens(value, line)?;
                Ok(Val::Unit)
            }
            Op::Swap { value, .. } | Op::Fetch { value, .. } => {
                e.tokens(value, line)?;
                Ok(any(e))
            }
            Op::Cas { old, new, .. } => {
                let old = e.tokens(old, line)?;
                e.tokens(new, line)?;
                let old = e.coerce(old, &ty, line)?;
                let ok = e.terms.fresh("the cas succeeds", super::term::BOOL);
                Ok(Val::Result { ok, good: Box::new(old), bad: Box::new(any(e)) })
            }
            Op::Fence { .. } | Op::Choose(_) => Ok(Val::Unit),
        }
    }

    fn weak_types(&self, place: &Place) -> Option<Ty> {
        self.world.constants.get(&weak_marker(&place.name)).and_then(|v| match v {
            Val::Opaque(ty) => Some(parse_ty(ty)),
            _ => None,
        })
    }

    fn code(&self, e: &mut Eval<'_>, code: &Code<'_>, late: &mut Vec<Left>) -> Result<()> {
        match code {
            Code::Defer(effect) => {
                late.push(self.late.defer(e, *effect)?);
                Ok(())
            }
            Code::Perform(effect, left) => self.late.perform(e, self.slot, *effect, *left),
            Code::Stmt(s) => e.structured(s, true, self.types),
            Code::Unlock(guard) => release(e, guard),
            Code::Dispatch { arms, timeout, line } => e.dispatch(arms, *timeout, *line, self.types),
            Code::Pick { id, arms, line } => {
                let Some(incoming) = e.incoming.clone() else { return refuse(*line, "a `receive` inside a step") };
                let mut arm = e.terms.bv(64, arms.len() as u64);
                let mut unmatched = incoming.took;
                let mut chosen = Vec::new();
                for (k, a) in arms.iter().enumerate() {
                    let (fits, _) = e.takes((&a.pattern, a.from.as_deref(), a.guard.as_ref()), &incoming.from, &incoming.message, a.line)?;
                    chosen.push((e.terms.and(&[unmatched, fits]), k as u64));
                    let not = e.terms.not(fits);
                    unmatched = e.terms.and(&[unmatched, not]);
                }
                for (this, k) in chosen {
                    let k = e.terms.bv(64, k);
                    arm = e.terms.ite(this, k, arm);
                }
                let handled = e.terms.not(unmatched);
                e.require(handled, *line);
                e.set_local(&format!("__dg_arm_{id}"), Val::Int { signed: false, t: arm }, *line)?;
                let held = Val::Option { some: incoming.took, inner: Box::new(Val::Tuple(vec![incoming.from, incoming.message])) };
                e.set_local(&format!("{}{id}", super::mail::KEPT), held, *line)
            }
            Code::Forget(id) => {
                let name = format!("{}{id}", super::mail::KEPT);
                let empty = e.zero(&self.types[&name], &name);
                e.set_local(&name, empty, 0)
            }
            Code::Start { var, from, to, line } => {
                let (from, to) = (e.tokens(from, *line)?, e.tokens(to, *line)?);
                e.set_local(var, from, *line)?;
                e.set_local(&format!("__end_{var}"), to, *line)
            }
            Code::Next { var, line } => {
                let old = e.tokens(&crate::sugar::toks(var, *line), *line)?;
                let new = e.binary("+", old, Val::lit(1), *line)?;
                e.set_local(var, new, *line)
            }
        }
    }
}

fn weak_marker(name: &str) -> String {
    format!("the type of {name}")
}

/// Records the type of each location whose values are not tracked.
fn mark_weak(program: &Program, world: &mut World) {
    for s in program.shared.iter().filter(|s| world.weak.contains(&s.name)) {
        if let SharedKind::Atomic { prim } | SharedKind::AtomicArray { prim, .. } = &s.kind {
            world.constants.insert(weak_marker(&s.name), Val::Opaque(prim.clone()));
        }
    }
}

fn satisfied(e: &mut Eval<'_>, closure: &Tokens, name: &str, v: Val, line: u32) -> Result<T> {
    let parsed = super::syntax::expression(closure, line)?;
    let super::syntax::ExprKind::Method(_, _, args) = *parsed.kind else { unreachable!() };
    let super::syntax::ExprKind::Closure(_, body) = &*args[0].kind else { unreachable!() };
    let v = e.bind(name, v, body)?;
    e.truth(v, line)
}

/// Whether a step leaves a value without the type it had. What is opaque stays so: reading it is
/// refused where it is read.
fn untyped(before: &Val, after: &Val) -> bool {
    match (before, after) {
        (Val::Opaque(_), _) | (_, Val::Opaque(_)) => false,
        (Val::Bool(_), Val::Bool(_))
        | (Val::Int { .. }, Val::Int { .. })
        | (Val::MathInt(_), Val::MathInt(_))
        | (Val::Words { .. }, Val::Words { .. })
        | (Val::Slice { .. }, Val::Slice { .. })
        | (Val::Unit, Val::Unit) => false,
        (Val::Map(_), Val::Map(_)) | (Val::Set { .. }, Val::Set { .. }) | (Val::Pid { .. }, Val::Pid { .. }) => false,
        (Val::Enum { cases: a, .. }, Val::Enum { cases: b, .. }) => a.len() != b.len() || a.iter().zip(b).any(|(a, b)| !matches!(b, Val::Never) && untyped(a, b)),
        (Val::Struct(_, a), Val::Struct(_, b)) => a.iter().any(|(name, a)| b.get(name).is_none_or(|b| untyped(a, b))),
        (Val::Array(a), Val::Array(b)) | (Val::Tuple(a), Val::Tuple(b)) => a.len() != b.len() || a.iter().zip(b).any(|(a, b)| untyped(a, b)),
        (Val::Option { inner: a, .. }, Val::Option { inner: b, .. }) => !matches!(**b, Val::Never) && untyped(a, b),
        (Val::Result { good: a, bad: c, .. }, Val::Result { good: b, bad: d, .. }) => {
            [(a, b), (c, d)].into_iter().any(|(a, b)| !matches!(**b, Val::Never) && untyped(a, b))
        }
        _ => true,
    }
}

fn like(e: &mut Eval<'_>, current: &Val, v: Val, line: u32) -> Result<Val> {
    match (current, v) {
        (Val::Int { signed, t }, v @ (Val::Lit(..) | Val::Lits(..))) => {
            let ty = Ty::Int(e.terms.width(*t), *signed);
            e.coerce(v, &ty, line)
        }
        (Val::MathInt(_), v @ (Val::Lit(..) | Val::Lits(..))) => e.coerce(v, &Ty::MathInt, line),
        (_, Val::Opaque(what)) => refuse(line, what),
        (_, v) if vague(&v) => refuse(line, UNWRITTEN),
        (_, v) if e.mistyped(current, &v) => refuse(line, MISTYPED),
        (_, v) => Ok(v),
    }
}

fn replaced(e: &mut Eval<'_>, base: Val, index: Val, v: Val, line: u32) -> Result<Val> {
    match base {
        Val::Array(parts) => {
            let index = e.int(index, 64, line)?;
            let mut out = Vec::new();
            for (k, old) in parts.into_iter().enumerate() {
                let here = e.terms.bv(64, k as u64);
                let here = e.terms.eq(index, here);
                out.push(e.merge(here, v.clone(), old, line)?);
            }
            Ok(Val::Array(out))
        }
        Val::Words { elem, len, words } => {
            let index = e.int(index, 64, line)?;
            let (Val::Bool(t) | Val::Int { t, .. }) = v else { return refuse(line, "a stored value that is not a word") };
            Ok(Val::Words { elem, len, words: e.terms.store(words, index, t) })
        }
        _ => refuse(line, "a store to this array"),
    }
}

impl From<Refusal> for String {
    fn from(r: Refusal) -> String {
        if r.line == 0 { r.what } else { format!("line {}: {}", r.line, r.what) }
    }
}

/// An integer literal, with or without a suffix, as one token.
fn mutates_or_shadows(body: &[Stmt], var: &str) -> bool {
    let mut touched = false;
    crate::ast::walk(body, &mut |s| match &s.kind {
        StmtKind::Assign { name, .. } if name == var => touched = true,
        StmtKind::For { var: v, .. } if crate::sema::for_var(v, s.line) == var => touched = true,
        StmtKind::Let { name, .. } if name == var => touched = true,
        StmtKind::Rust(tokens) => {
            for (i, t) in tokens.iter().enumerate() {
                if !t.is_ident() || t.text != var {
                    continue;
                }
                let prev_mut = i > 0 && tokens[i - 1].is("mut");
                let next_assign = tokens.get(i + 1).is_some_and(|n| {
                    matches!(
                        n.text.as_str(),
                        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                    )
                });
                if prev_mut || next_assign {
                    touched = true;
                }
            }
        }
        _ => {}
    });
    touched
}

fn literal_int(tokens: &[Token]) -> Option<i128> {
    let [t] = tokens else { return None };
    let digits: String = t.text.chars().take_while(|c| c.is_ascii_digit() || *c == '_').filter(|c| *c != '_').collect();
    let rest = &t.text[t.text.chars().take_while(|c| c.is_ascii_digit() || *c == '_').count()..];
    let typed = rest.is_empty() || ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"].contains(&rest);
    if digits.is_empty() || !typed {
        return None;
    }
    digits.parse().ok()
}

/// Whether an integer of `width` bits can be `n`, which is not negative.
fn holds_literal(width: u32, signed: bool, n: i128) -> bool {
    u64::try_from(n).is_ok_and(|n| n.checked_shr(width - u32::from(signed)).is_none_or(|rest| rest == 0))
}

fn trim_semi(tokens: &[Token]) -> &[Token] {
    if tokens.last().is_some_and(|t| t.is(";")) { &tokens[..tokens.len() - 1] } else { tokens }
}

fn parse_init_stmt(s: &Stmt) -> Option<(String, i128)> {
    match &s.kind {
        StmtKind::Let { name, rhs: Rhs::Expr(e), .. } => Some((name.clone(), literal_int(trim_semi(e))?)),
        StmtKind::Rust(tokens) => {
            let t = trim_semi(tokens);
            let (name, eq_at) = if t.first().is_some_and(|tok| tok.is("let")) {
                let mut i = 1;
                if t.get(i).is_some_and(|tok| tok.is("mut")) {
                    i += 1;
                }
                let name = t.get(i)?.text.clone();
                if !t[i].is_ident() {
                    return None;
                }
                let eq_at = t.iter().position(|tok| tok.is("="))?;
                (name, eq_at)
            } else if t.len() >= 3 && t[0].is_ident() && t[1].is("=") {
                (t[0].text.clone(), 1)
            } else {
                return None;
            };
            let val = literal_int(&t[eq_at + 1..])?;
            Some((name, val))
        }
        _ => None,
    }
}

fn is_inc_by_one(s: &Stmt, var: &str) -> bool {
    let StmtKind::Rust(tokens) = &s.kind else { return false };
    let t = trim_semi(tokens);
    let plus_eq = t.len() == 3 && t[0].is_ident() && t[0].text == var && t[1].is("+=") && literal_int(&t[2..3]) == Some(1);
    let assign_plus = t.len() == 5
        && t[0].is_ident()
        && t[0].text == var
        && t[1].is("=")
        && t[2].is_ident()
        && t[2].text == var
        && t[3].is("+")
        && literal_int(&t[4..5]) == Some(1);
    plus_eq || assign_plus
}

fn touches_var_write(tokens: &[Token], var: &str) -> bool {
    const ASSIGN_OPS: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="];
    for w in tokens.windows(2) {
        if w[0].is_ident() && w[0].text == var && w[1].kind == crate::lexer::Kind::Punct && ASSIGN_OPS.contains(&w[1].text.as_str()) {
            return true;
        }
    }
    for w in tokens.windows(3) {
        if w[0].is("&") && w[1].is("mut") && w[2].is_ident() && w[2].text == var {
            return true;
        }
    }
    false
}

fn bounded_loop(last_init: Option<&(String, i128)>, cond: Option<&Tokens>, body: &[Stmt]) -> Option<(String, i128, i128)> {
    let (var, lo) = last_init?.clone();
    let (last, others) = body.split_last()?;
    if !is_inc_by_one(last, &var) {
        return None;
    }
    let mut bad = false;
    crate::ast::walk(others, &mut |s| match &s.kind {
        StmtKind::Continue => bad = true,
        StmtKind::Assign { name, .. } | StmtKind::Let { name, .. } if name == &var => bad = true,
        _ => bad |= s.tokens().into_iter().any(|tokens| touches_var_write(tokens, &var)),
    });
    if bad {
        return None;
    }
    let hi_excl = if let Some(cond) = cond {
        let [a, op, b] = cond.as_slice() else { return None };
        if !a.is_ident() || a.text != var {
            return None;
        }
        let hi = literal_int(std::slice::from_ref(b))?;
        match op.text.as_str() {
            "<" => hi,
            "<=" => hi.checked_add(1)?,
            _ => return None,
        }
    } else {
        let mut found = None;
        for s in others {
            if let StmtKind::If { cond, then, otherwise: None } = &s.kind {
                if matches!(then.as_slice(), [Stmt { kind: StmtKind::Break, .. }]) {
                    let [a, op, b] = cond.as_slice() else { continue };
                    let hi = if a.is_ident() && a.text == var && matches!(op.text.as_str(), "==" | ">=") {
                        literal_int(std::slice::from_ref(b))
                    } else if b.is_ident() && b.text == var && matches!(op.text.as_str(), "==" | "<=") {
                        literal_int(std::slice::from_ref(a))
                    } else {
                        None
                    };
                    if let Some(hi) = hi {
                        found = Some(hi.checked_add(1)?);
                        break;
                    }
                }
            }
        }
        found?
    };
    // A loop that looks for its last turn only once inside has one from any start, or none ever.
    if (lo < hi_excl || lo == hi_excl && cond.is_some()) && hi_excl.checked_sub(lo)? <= 512 {
        Some((var, lo, hi_excl))
    } else {
        None
    }
}
