//! The program as a transition system: one location per interleaving point, and one transition
//! for each pair of locations a process can move between in a single coarse step.
//!
//! The locations and their order are those of the model that the explorer runs (`model.rs`).

mod late;
pub mod witness;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use self::late::{Effect, Late, Left, Lists};
use self::witness::{Graph, Witnesses};
use super::eval::{Guard, parse_ty, vague, Eval, Function, Kept, Place as Position, ProcShape, Site, Slot, State, Ty, Val, Variant, World, MISTYPED, UNWRITTEN};
use super::mail::{Arrival, Mail};
use super::saved::written::standing;
use super::sets::{By, Placed, Sets};
use super::syntax::{refuse, Expr, ExprKind, Refusal, Result};
use super::term::{Env, Scalar, Sort, Terms, Value, T};
use crate::ast::{FetchOp, InvariantScope, Op, Place, Program, ReceiveArm, Rhs, SharedKind, Stmt, StmtKind, Timeout, Tokens};
use crate::lexer::{render, Token};
use crate::sugar::split_top;

/// Slots for an indexed set of symbolic size: the process that moves and two others, which is
/// every case a predicate over two processes can distinguish.
const REPRESENTATIVES: usize = 3;
const EXPLICIT: u64 = 6;
const PATHS: usize = 4096;
/// How often a step may repeat a loop whose every turn its literals decide.
const REPEATS: usize = 1024;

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

enum Term {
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
    term: Term,
    /// At the head of a `for` over literals, the most times that one step can pass it.
    turns: Option<usize>,
    /// The `for` loops over literals that this location is inside: each variable and its range.
    within: Vec<(String, i128, i128)>,
    /// The head of the `for` over literals that this location starts, whose turns start again here.
    restarts: Option<usize>,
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
}

struct Loop {
    exit: usize,
    again: usize,
    guards: usize,
}

#[derive(Default)]
struct Builder<'a> {
    at: Vec<Location<'a>>,
    guards: Vec<Guard>,
    arms: Vec<(usize, &'a ReceiveArm)>,
    loops: Vec<Loop>,
    fine: bool,
    late: Late<'a>,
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
            within: Vec::new(),
            restarts: None,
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
            self.unlock(at, guard);
        }
    }

    fn unlock(&mut self, at: usize, guard: Guard) {
        if self.fine {
            self.defer(at, Effect::Unlock(guard));
        } else {
            self.at[at].code.push(Code::Unlock(guard));
        }
    }

    fn defer(&mut self, at: usize, effect: Effect<'a>) {
        self.at[at].code.push(Code::Defer(self.late.sites.len()));
        self.late.sites.push(effect);
    }

    fn lower(&mut self, stmts: &'a [Stmt], mut cur: usize) -> Result<usize> {
        let mut stmts = stmts.iter().peekable();
        while let Some(s) = stmts.next() {
            if !(s.is_interleaving_point() || s.needs_lowering()) {
                self.at[cur].code.push(Code::Stmt(s));
                continue;
            }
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
                    let last = self.lower(body, acquired)?;
                    self.guards.pop();
                    self.unlock(last, guard);
                    cur = last;
                }
                StmtKind::If { cond, then, otherwise } => {
                    if cond.first().is_some_and(|t| t.is("let")) {
                        return refuse(s.line, "`if let`");
                    }
                    let (t, e, join) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.at[cur].term = Term::Branch(cond.clone(), t, e);
                    let end = self.lower(then, t)?;
                    self.goto(end, join);
                    let end = self.lower(otherwise.as_deref().unwrap_or(&[]), e)?;
                    self.goto(end, join);
                    cur = join;
                }
                StmtKind::While { cond, body } => {
                    let (head, inside, exit) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.at[head].term = Term::Branch(cond.clone(), inside, exit);
                    self.loops.push(Loop { exit, again: head, guards: self.guards.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::Loop { body } => {
                    let (head, exit) = (self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.loops.push(Loop { exit, again: head, guards: self.guards.len() });
                    let end = self.lower(body, head)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::For { var, iter, body } => {
                    let ends = split_top(iter, "..");
                    let [from, to] = ends.as_slice() else { return refuse(s.line, "this `for` range") };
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
    pub next: State,
    pub arrival: Option<Arrival>,
    pub sites: Vec<Site>,
    /// The step reads a value that stands for any of several.
    pub drawn: bool,
}

/// A process about to step from a location: whether it can, and what may go wrong when it does.
pub struct Stop {
    pub slot: usize,
    pub from: usize,
    /// The process exists and is here.
    pub here: Vec<T>,
    /// Whether it can step. A wait on a value that is not tracked counts as one that may last.
    pub enabled: T,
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
    pub assumed: Vec<String>,
    /// The names that processes give their own index.
    pub indexes: Vec<String>,
    /// Limits on the params that the model's values meet.
    pub bounds: Vec<String>,
    /// How many of `shape` are the model's constraints on its params.
    pub stated: usize,
    /// The limit of a promise whose steps are counted, if it is a number.
    pub limit: Option<u64>,
    /// Predicates that only the explorer judges, but whose evaluation must not fail either.
    pub watched: Vec<(String, Tokens)>,
    /// Declarations that only the explorer evaluates.
    pub unread: Vec<String>,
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
    if !setup.program.fine {
        return Ok(assemble(setup, terms, None)?.0);
    }
    let (_, lates) = assemble(setup, &mut Terms::default(), None)?;
    let lists: Vec<Lists> = lates.into_iter().map(|late| late.found.map(RefCell::into_inner).unwrap_or_default()).collect();
    Ok(assemble(setup, terms, Some(&lists))?.0)
}

/// Without `lists`, the program of `--fine` stands for no run yet: its steps only show which lists they
/// leave behind.
fn assemble<'a>(setup: &Setup<'a>, terms: &mut Terms, lists: Option<&[Lists]>) -> Result<(System<'a>, Vec<Late<'a>>)> {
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
    let weak = crate::sema::analyze(&live).map_or(symbols.weak, |(symbols, _)| symbols.weak);
    let mut world = World { weak: weak.iter().chain(&symbols.havoc).cloned().collect(), ..World::default() };
    world.auxes = program.auxes.iter().map(|a| a.name.clone()).collect();
    mark_weak(program, &mut world);
    items(program, &mut world);
    let (mut constraints, mut opening) = (Vec::new(), Vec::new());
    let params = constants(setup, &mut world, terms, &mut constraints, &mut opening)?;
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
    for proc in &program.procs {
        if proc.dormant {
            return refuse(proc.line, format!("the dormant process `{}`", proc.name));
        }
        if proc.may_panic {
            return refuse(proc.line, format!("`#[may_panic]` on `{}`", proc.name));
        }
        let mut b = Builder { fine: program.fine, ..Builder::default() };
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
        });
        locations.push(b.at);
        lates.push(b.late);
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
    world.mail = Mail::of(&live, &world, &setup.facts, setup.ordered)?;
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
                if !matches!(op, Op::Load { .. } | Op::Fetch { kind: FetchOp::Add | FetchOp::Sub, .. }) {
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
    if !program.fine || lists.is_some() {
        for (all, graph) in locations.iter_mut().zip(&graphs) {
            for (at, location) in all.iter_mut().enumerate().filter(|(at, l)| l.boundary && !graph.contains_key(&(*at as u64))) {
                debug_assert!(at > 0, "every process starts at its first place");
                (location.boundary, location.cut) = (false, true);
            }
        }
    }
    if setup.asked.iter().any(|t| t.iter().any(|t| t.is("count"))) {
        let any = arbitrary(program, &world, terms, &types, &tallied, &init)?;
        let other = arbitrary(program, &world, terms, &types, &tallied, &init)?;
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
        let late = promise.late(&world, terms, &init, None)?;
        init.globals.insert(LATE.to_owned(), Val::Int { signed: false, t: late });
    }
    let state = arbitrary(program, &world, terms, &types, &tallied, &init)?;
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
    // Where a process pauses inside a `for` over literals, its variable is in the loop's range.
    for slot in &state.slots {
        for (at, location) in locations[slot.set].iter().enumerate().filter(|(_, l)| l.boundary && !l.within.is_empty()) {
            let at = terms.bv(16, at as u64);
            let here = terms.eq(slot.pc, at);
            for (var, lo, hi) in &location.within {
                let (Some(Val::Int { signed, t }), Some(Val::Int { t: end, .. })) = (slot.locals.get(var), slot.locals.get(&format!("__end_{var}"))) else { continue };
                let width = terms.width(*t);
                let bits = |n: i128| if width >= 128 { n as u64 } else { (n as u64) & if width >= 64 { u64::MAX } else { (1u64 << width) - 1 } };
                let (lo, hi) = (terms.bv(width, bits(*lo)), terms.bv(width, bits(*hi)));
                let (le, lt) = if *signed { ("bvsle", "bvslt") } else { ("bvule", "bvult") };
                let above = terms.cmp(le, lo, *t);
                let below = terms.cmp(lt, *t, hi);
                let ends = if terms.width(*end) == width { terms.eq(*end, hi) } else { terms.bool(true) };
                let inside = terms.and(&[above, below, ends]);
                let fact = terms.implies(here, inside);
                shape.push(fact);
            }
        }
    }
    shape.extend(genuine(&world, terms, &state));
    let (mut transitions, mut mirrored, mut stops) = (Vec::new(), Vec::new(), Vec::new());
    for (slot, mover) in state.slots.iter().enumerate() {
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
                    slot,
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
    let mut starts = Vec::new();
    for (a, b) in init.slots.iter().zip(&state.slots) {
        starts.extend([terms.eq(a.index, b.index), terms.eq(a.exists, b.exists)]);
    }
    let indexes = program.procs.iter().filter_map(|p| p.index.as_ref()).map(|(var, _, _)| var.clone()).collect();
    let daemons = program.procs.iter().map(|p| p.daemon).collect();
    let fair = program.procs.iter().map(|p| !p.unfair).collect();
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
        params,
        pinned,
        offsets,
        tallied,
        linked,
        stepped: stepped(program),
        assumed,
        stated,
        bounds,
        limit,
        watched: watched(program),
        unread: unread(program),
        indexes,
    };
    Ok((system, lates))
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
    let refused = program.refinements.iter().filter(|r| crate::spec_proof::evaluated(program, r).is_err());
    let refinements = refused.map(refinement);
    refinements.chain(program.monitors.iter().map(|m| format!("the monitor `{}`", m.name))).collect()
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
            if s.op().is_some() || matches!(s.kind, StmtKind::Send { .. }) || names.iter().any(|n| outside.contains(n) || guards.contains(*n)) {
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

fn items(program: &Program, world: &mut World) {
    let refined: Vec<_> = program.refinements.iter().filter_map(|r| crate::spec_proof::evaluated(program, r).ok()).flat_map(|(items, _)| items).collect();
    for item in program.rust_items.iter().chain(&refined) {
        let name = item.name.clone().unwrap_or_default();
        match item.keyword.as_str() {
            "enum" => {
                if let Some(variants) = variants(&item.body) {
                    world.enums.insert(name, variants);
                }
            }
            "struct" => {
                let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
                let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { continue };
                world.structs.insert(name, typed(crate::messages::named_fields(&item.body[open + 1..close])));
            }
            "fn" => {
                if let Some(f) = function(&item.body) {
                    world.functions.insert(name, f);
                }
            }
            _ => {}
        }
    }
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

fn function(body: &[Token]) -> Option<Function> {
    let open = body.iter().position(|t| t.is("("))?;
    if body[..open].iter().any(|t| t.is("<")) {
        return None;
    }
    let mut depth = 0;
    let close = open
        + body[open..].iter().position(|t| {
            depth += i32::from(t.is("(")) - i32::from(t.is(")"));
            depth == 0
        })?;
    let brace = close + body[close..].iter().position(|t| t.is("{"))?;
    let mut params = Vec::new();
    for p in split_top(&body[open + 1..close], ",").iter().filter(|p| !p.is_empty()) {
        let colon = p.iter().position(|t| t.is(":"))?;
        let mut ty = &p[colon + 1..];
        let by_ref = ty.len() > 1 && ty[0].is("&") && ty[1].is("mut");
        while ty.first().is_some_and(|t| t.is("&") || t.is("mut")) {
            ty = &ty[1..];
        }
        params.push((p[colon - 1].text.clone(), by_ref, parse_ty(&render(ty))));
    }
    let result = match body[close + 1..brace].split_first() {
        Some((arrow, ty)) if arrow.is("->") => parse_ty(&render(ty)),
        _ => Ty::Unit,
    };
    Some(Function { params, result, body: body[brace + 1..body.len() - 1].to_vec() })
}

fn constants(setup: &Setup<'_>, world: &mut World, terms: &mut Terms, stated: &mut Vec<(T, String)>, opening: &mut Vec<Site>) -> Result<Vec<(String, T, Option<u64>)>> {
    let program = setup.program;
    for v in &program.variants {
        let on = terms.bool(setup.selected.contains(&v.name));
        world.constants.insert(v.name.clone(), Val::Bool(on));
    }
    for item in program.rust_items.iter().filter(|i| i.keyword == "const") {
        let line = item.body.first().map_or(0, |t| t.line);
        let parts = (item.body.iter().position(|t| t.is(":")), item.body.iter().position(|t| t.is("=")));
        let (Some(colon), Some(equals)) = parts else { continue };
        let ty = parse_ty(&render(&item.body[colon + 1..equals]));
        let end = item.body.iter().rposition(|t| t.is(";")).unwrap_or(item.body.len());
        let v = Eval::new(world, terms, State::default()).typed_tokens(&item.body[equals + 1..end], &ty, line);
        if let Ok(v) = v {
            world.constants.insert(item.name.clone().unwrap_or_default(), v);
        }
    }
    let mut symbolic = Vec::new();
    for p in &program.params {
        let ty = parse_ty(&render(&p.ty));
        let mut e = Eval::new(world, terms, State::default());
        let given = e.typed_tokens(&p.value, &ty, p.line);
        let pinned = setup.pinned.contains(&p.name) || !matches!(ty, Ty::Int(..));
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
                out.push(Slot { set, index: terms.bv(64, n), exists: terms.bool(true), pc, locals: BTreeMap::new() });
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
            out.push(Slot { set, index, exists, pc, locals: BTreeMap::new() });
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
    let mut e = Eval::new(world, terms, State { globals: BTreeMap::new(), slots });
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
        }
    }
    world.mail.open(world, e.terms, &mut e.state);
    for a in program.auxes.iter().filter(|a| !world.sets.derived.contains_key(&a.name)) {
        let ty = parse_ty(&render(&a.ty));
        let mut v = e.typed_tokens(&a.init, &ty, a.line).unwrap_or_else(|r| {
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
    Ok(())
}

/// A state about which nothing is known, in the shape of the initial one.
fn arbitrary(
    program: &Program,
    world: &World,
    terms: &mut Terms,
    types: &[BTreeMap<String, Ty>],
    tallied: &[String],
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
        Val::Struct(kind, fields) => {
            Val::Struct(kind.clone(), fields.iter().map(|(f, v)| (f.clone(), blank(e, v, &format!("{name}.{f}")))).collect())
        }
        Val::Array(parts) => Val::Array(parts.iter().enumerate().map(|(k, v)| blank(e, v, &format!("{name}[{k}]"))).collect()),
        Val::Tuple(parts) => Val::Tuple(parts.iter().enumerate().map(|(k, v)| blank(e, v, &format!("{name}.{k}"))).collect()),
        Val::Words { elem, len, words } => {
            let sort = e.terms.sort(*words);
            Val::Words { elem: elem.clone(), len: *len, words: e.terms.fresh(name, sort) }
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
    slot: usize,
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
        let working = self.enter(&mut e, location)?;
        e.facts.extend(working);
        let arrival = self.head(&mut e, location, &mut when)?;
        let enabled = if self.waits_unseen(location) { e.terms.bool(false) } else { e.terms.and(&when) };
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
            if *visits > 64 && *first != open || *visits > REPEATS {
                return refuse(l.line, "a loop that can repeat without an interleaving point");
            }
            e.state = path.state;
            e.guards.clone_from(&l.guards);
            e.path.clone_from(&path.when);
            self.enter(&mut e, l)?;
            for code in &l.code {
                self.code(&mut e, code, &mut path.late)?;
            }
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
        let stop = Stop { slot: self.slot, from, here: base.clone(), enabled, locked, facts: e.facts.clone(), sites: e.sites.clone(), drawn: e.drawn };
        let Some((guard, mut next)) = merged else { return Ok((None, stop)) };
        self.witnesses.step(self.world, e.terms, state, &mut next, self.slot, from, self.takes(from).as_deref());
        if let (Some(promise), Val::Int { t: before, .. }) = (self.promise, state.globals.get(LATE).unwrap_or(&Val::Unit)) {
            let late = promise.late(self.world, e.terms, &next, Some(*before))?;
            next.globals.insert(LATE.to_owned(), Val::Int { signed: false, t: late });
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
        let mut when = base;
        when.push(guard);
        when.append(&mut e.facts);
        Ok((Some(Transition { slot: self.slot, from, when, next, sites: e.sites, drawn: e.drawn, arrival }), stop))
    }

    /// A wait for a value that the engine does not track.
    fn waits_unseen(&self, l: &Location<'_>) -> bool {
        matches!(&l.head, Head::Op(Op::Load { until: Some(_), place, .. }, _) if self.world.weak.contains(&place.name))
    }

    /// The word whose value the step from `from` takes for itself, as a ticket is taken.
    fn takes(&self, from: usize) -> Option<String> {
        match &self.locations[from].head {
            Head::Op(Op::Fetch { place, .. }, _) if place.index.is_none() => Some(place.name.clone()),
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
        e.scopes = vec![BTreeMap::new()];
        for (id, arm) in &l.arms {
            let Some((has, from, message)) = self.kept(e, *id) else { continue };
            let (fits, bound) = e.takes((&arm.pattern, arm.from.as_deref(), None), &from, &message, arm.line)?;
            e.scopes.push(bound);
            out.extend([has, fits]);
        }
        e.scopes.push(BTreeMap::new());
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
                Ok(Val::Result { ok: hit, good: Box::new(old), bad: Box::new(current) })
            }
            Op::Fence | Op::Choose(_) => Ok(Val::Unit),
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
            Op::Fence | Op::Choose(_) => Ok(Val::Unit),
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
        (Val::Bool(_), Val::Bool(_)) | (Val::Int { .. }, Val::Int { .. }) | (Val::Words { .. }, Val::Words { .. }) | (Val::Unit, Val::Unit) => false,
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
