//! The program as a transition system: one location per interleaving point, and one transition
//! for each pair of locations a process can move between in a single coarse step.
//!
//! The locations and their order are those of the model that the explorer runs (`model.rs`).

use std::collections::{BTreeMap, BTreeSet};

use super::eval::{parse_ty, Eval, Function, Place as Position, ProcShape, Slot, State, Ty, Val, World};
use super::syntax::{refuse, Refusal, Result};
use super::term::{Scalar, Sort, Terms, T};
use crate::ast::{FetchOp, InvariantScope, Op, Place, Program, Rhs, SharedKind, Stmt, StmtKind, Tokens};
use crate::lexer::{render, Token};
use crate::sugar::split_top;

/// Slots for an indexed set of symbolic size: the process that moves and two others, which is
/// every case a predicate over two processes can distinguish.
const REPRESENTATIVES: usize = 3;
const EXPLICIT: u64 = 6;
const PATHS: usize = 4096;

enum Code<'a> {
    Stmt(&'a Stmt),
    Unlock(String),
    Start { var: String, from: Tokens, to: Tokens, line: u32 },
    Next { var: String, line: u32 },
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
    Lock { lock: String, until: Option<&'a Tokens> },
}

pub struct Location<'a> {
    pub line: u32,
    pub text: String,
    head: Head<'a>,
    pub boundary: bool,
    label: Option<String>,
    guards: Vec<(String, String)>,
    code: Vec<Code<'a>>,
    term: Term,
}

struct Loop {
    exit: usize,
    again: usize,
    guards: usize,
}

#[derive(Default)]
struct Builder<'a> {
    at: Vec<Location<'a>>,
    guards: Vec<(String, String)>,
    loops: Vec<Loop>,
}

impl<'a> Builder<'a> {
    fn add(&mut self, line: u32, text: &str, head: Head<'a>, boundary: bool) -> usize {
        self.at.push(Location {
            line,
            text: text.to_owned(),
            head,
            boundary,
            label: None,
            guards: self.guards.clone(),
            code: Vec::new(),
            term: Term::Open,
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
            let lock = self.guards[k].1.clone();
            self.at[at].code.push(Code::Unlock(lock));
        }
    }

    fn lower(&mut self, stmts: &'a [Stmt], mut cur: usize) -> Result<usize> {
        for s in stmts {
            if !(s.is_interleaving_point() || s.needs_lowering()) {
                self.at[cur].code.push(Code::Stmt(s));
                continue;
            }
            match &s.kind {
                StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => {
                    cur = self.step(cur, s, Head::Op(op, Some(name.clone())));
                }
                StmtKind::OpStmt(op) => cur = self.step(cur, s, Head::Op(op, None)),
                StmtKind::Label(name) => {
                    cur = self.step(cur, s, Head::None);
                    self.at[cur].label = Some(name.clone());
                }
                StmtKind::Lock { index: Some(_), .. } => return refuse(s.line, "an array of locks"),
                StmtKind::Lock { guard, lock, until, body, .. } => {
                    let head = Head::Lock { lock: lock.clone(), until: until.as_ref() };
                    self.guards.push((guard.clone(), lock.clone()));
                    let acquired = self.step(cur, s, head);
                    let last = self.lower(body, acquired)?;
                    self.guards.pop();
                    self.at[last].code.push(Code::Unlock(lock.clone()));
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
                    cur = exit;
                }
                StmtKind::Block(body) => cur = self.lower(body, cur)?,
                StmtKind::Break | StmtKind::Continue => {
                    let Some(target) = self.loops.last() else { return refuse(s.line, "`break` outside a loop") };
                    let to = if matches!(s.kind, StmtKind::Break) { target.exit } else { target.again };
                    let keep = target.guards;
                    if matches!(self.at[cur].term, Term::Open) {
                        self.unlock_beyond(cur, keep);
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
                StmtKind::Receive { .. } => return refuse(s.line, "`receive`: message passing"),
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
    pub sites: Vec<super::eval::Site>,
}

pub struct System<'a> {
    pub world: World,
    pub locations: Vec<Vec<Location<'a>>>,
    pub state: State,
    /// What holds of `state` by construction: slots of a set are distinct members in its range.
    pub shape: Vec<T>,
    pub init: State,
    pub starts: Vec<T>,
    pub start_sites: Vec<super::eval::Site>,
    pub transitions: Vec<Transition>,
    /// Steps of the other representatives, which the simulation takes and the proof covers by symmetry.
    pub mirrored: Vec<Transition>,
    pub params: Vec<(String, T, Option<u64>)>,
    /// The values of the params held at the model's.
    pub pinned: Vec<T>,
    /// The params that the program adds or subtracts.
    pub offsets: Vec<T>,
    /// Shared words that only `fetch +=` and `fetch -=` change, by explicit processes.
    pub tallied: Vec<String>,
    /// The locals of each set that some statement uses together with shared or aux state.
    pub linked: Vec<BTreeSet<String>>,
    pub assumed: Vec<String>,
}

pub fn tally(name: &str) -> String {
    format!("__added_{name}")
}

pub struct Setup<'a> {
    pub program: &'a Program,
    pub selected: &'a [String],
    /// Params fixed at the model's value instead of standing for every value of their type.
    pub pinned: &'a [String],
    pub offsets: &'a [String],
}

fn at<X>(line: u32) -> impl FnOnce(crate::diag::Error) -> Result<X> {
    move |e| refuse(line, e.to_string())
}

pub fn build<'a>(setup: &Setup<'a>, terms: &mut Terms) -> Result<System<'a>> {
    let program = setup.program;
    if program.unwinds {
        return refuse(1, "`#![panic(unwind)]`: a caught panic");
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
    let (symbols, infos) = crate::sema::analyze(program).or_else(at(1))?;
    let mut world = World { weak: symbols.weak.iter().chain(&symbols.havoc).cloned().collect(), ..World::default() };
    world.auxes = program.auxes.iter().map(|a| a.name.clone()).collect();
    mark_weak(program, &mut world);
    items(program, &mut world);
    let mut constraints = Vec::new();
    let params = constants(setup, &mut world, terms, &mut constraints)?;
    let (mut shape, assumed): (Vec<T>, Vec<String>) = constraints.into_iter().unzip();

    let mut locations = Vec::new();
    for proc in &program.procs {
        if proc.mailbox.is_some() {
            return refuse(proc.line, format!("the mailbox of `{}`: message passing", proc.name));
        }
        if proc.dormant {
            return refuse(proc.line, format!("the dormant process `{}`", proc.name));
        }
        if proc.may_panic {
            return refuse(proc.line, format!("`#[may_panic]` on `{}`", proc.name));
        }
        let mut b = Builder::default();
        let entry = b.add(proc.line, "start", Head::None, true);
        let end = b.lower(&proc.body, entry)?;
        if matches!(b.at[end].term, Term::Open) {
            b.at[end].term = Term::Done;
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
                    (e.int(lo, 64, proc.line)?, e.int(hi, 64, proc.line)?)
                }
                None => (e.terms.bv(64, 0), e.terms.bv(64, 1)),
            }
        };
        let count = terms.as_bv(lo).zip(terms.as_bv(hi)).map(|(lo, hi)| hi.saturating_sub(lo));
        world.procs.push(ProcShape {
            name: proc.name.clone(),
            symbolic: count.is_none_or(|n| n > EXPLICIT),
            lo,
            hi,
            places: positions(&b.at, &labels),
            domain: proc.index.as_ref().map(|(_, lo, hi)| format!("{}..{}", crate::lexer::pretty(lo), crate::lexer::pretty(hi))),
            labels,
            done: b.at.len() as u64,
        });
        locations.push(b.at);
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
    let types: Vec<BTreeMap<String, Ty>> =
        infos.iter().map(|i| i.hoisted.iter().map(|h| (h.name.clone(), parse_ty(&h.ty))).collect()).collect();

    let mut writers: BTreeMap<String, (bool, bool)> = BTreeMap::new();
    for (k, proc) in program.procs.iter().enumerate() {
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

    let (init, start_sites) = initial(program, &world, terms, &types, &tallied, &mut shape)?;
    for name in &tallied {
        if let Val::Int { t, .. } = init.globals[name] {
            world.tallied.insert(name.clone(), t);
        }
    }
    let state = arbitrary(program, &world, terms, &types, &tallied, &init)?;
    for slot in &state.slots {
        let boundary = locations[slot.set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
        let mut real = Vec::new();
        for at in boundary.chain([world.procs[slot.set].done]) {
            let at = terms.bv(16, at);
            real.push(terms.eq(slot.pc, at));
        }
        shape.push(terms.or(&real));
    }
    let (mut transitions, mut mirrored) = (Vec::new(), Vec::new());
    for (slot, mover) in state.slots.iter().enumerate() {
        let first = !world.procs[mover.set].symbolic || state.slots.iter().position(|s| s.set == mover.set) == Some(slot);
        let into = if first { &mut transitions } else { &mut mirrored };
        for (from, location) in locations[mover.set].iter().enumerate() {
            if location.boundary {
                let index_var = program.procs[mover.set].index.as_ref().map(|(var, _, _)| var);
                let run =
                    Run { world: &world, locations: &locations[mover.set], types: &types[mover.set], tallied: &tallied, index_var, slot };
                into.extend(run.transition(terms, &state, from)?);
            }
        }
    }
    let mut starts = Vec::new();
    for (a, b) in init.slots.iter().zip(&state.slots) {
        starts.extend([terms.eq(a.index, b.index), terms.eq(a.exists, b.exists)]);
    }
    Ok(System { world, locations, state, shape, init, starts, start_sites, transitions, mirrored, params, pinned, offsets, tallied, linked: linked(program), assumed })
}

fn positions(all: &[Location<'_>], labels: &BTreeMap<String, Vec<u64>>) -> Vec<Position> {
    let names: Vec<(u64, String, Option<String>)> = all
        .iter()
        .enumerate()
        .filter(|(_, l)| l.boundary)
        .map(|(k, l)| {
            let text = if matches!(l.head, Head::Lock { .. }) { l.text.split(" {").next().unwrap_or(&l.text) } else { &l.text };
            let label = l.label.clone().filter(|name| labels[name].len() == 1);
            (k as u64, text.trim_end_matches([';', ' ']).to_owned(), label)
        })
        .collect();
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    names
        .iter()
        .map(|(at, statement, label)| {
            let nth = seen.entry(statement).or_default();
            *nth += 1;
            let several = names.iter().filter(|(_, s, _)| s == statement).count() > 1;
            Position { at: *at, label: label.clone(), statement: statement.clone(), nth: several.then_some(*nth) }
        })
        .collect()
}

fn linked(program: &Program) -> Vec<BTreeSet<String>> {
    let outside: BTreeSet<&str> =
        program.shared.iter().map(|s| s.name.as_str()).chain(program.auxes.iter().map(|a| a.name.as_str())).collect();
    let of = |proc: &crate::ast::Proc| {
        let (mut guards, mut found) = (BTreeSet::new(), BTreeSet::new());
        crate::ast::walk(&proc.body, &mut |s| {
            if let StmtKind::Lock { guard, .. } = &s.kind {
                guards.insert(guard.clone());
            }
        });
        found.extend(proc.index.iter().map(|(var, _, _)| var.clone()));
        crate::ast::walk(&proc.body, &mut |s| {
            let tokens = crate::lexer::lex(&s.source).unwrap_or_default();
            let names: Vec<&str> = tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.as_str()).collect();
            if s.op().is_some() || names.iter().any(|n| outside.contains(n) || guards.contains(*n)) {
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
    for item in &program.rust_items {
        let name = item.name.clone().unwrap_or_default();
        match item.keyword.as_str() {
            "struct" => {
                let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
                let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { continue };
                let mut fields = Vec::new();
                for field in split_top(&item.body[open + 1..close], ",") {
                    let Some(colon) = field.iter().position(|t| t.is(":")) else { continue };
                    fields.push((field[colon - 1].text.clone(), parse_ty(&render(&field[colon + 1..]))));
                }
                world.structs.insert(name, fields);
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

fn constants(setup: &Setup<'_>, world: &mut World, terms: &mut Terms, stated: &mut Vec<(T, String)>) -> Result<Vec<(String, T, Option<u64>)>> {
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
    let params: Vec<&str> = program.params.iter().map(|p| p.name.as_str()).collect();
    for c in program.models.iter().filter(|m| m.name.is_none()).flat_map(|m| &m.constraints) {
        let free = crate::sema::free_identifiers(c);
        let only_params = !free.is_empty() && free.iter().all(|t| params.contains(&t.text.as_str()) || t.is("as"));
        if only_params {
            let line = c[0].line;
            let mut e = Eval::new(world, terms, State::default());
            let v = e.tokens(c, line)?;
            let t = e.truth(v, line)?;
            stated.push((t, render(c)));
        }
    }
    Ok(symbolic)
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
            let index = terms.fresh(&format!("{} index {}", p.name, k), Sort::Scalar(Scalar::Bv(64)));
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
            out.push(Slot { set, index, exists, pc, locals: BTreeMap::new() });
        }
    }
    out
}

type Opening = (State, Vec<super::eval::Site>);

fn initial(
    program: &Program,
    world: &World,
    terms: &mut Terms,
    types: &[BTreeMap<String, Ty>],
    tallied: &[String],
    shape: &mut Vec<T>,
) -> Result<Opening> {
    let slots = slots(world, terms, shape);
    let mut e = Eval::new(world, terms, State { globals: BTreeMap::new(), slots });
    for s in &program.shared {
        if world.weak.contains(&s.name) {
            continue;
        }
        let ty = match &s.kind {
            SharedKind::Mutex { len: Some(_), .. } => return refuse(s.line, "an array of locks"),
            SharedKind::Mutex { inner, len: None } => parse_ty(&render(inner)),
            SharedKind::Atomic { prim } => parse_ty(prim),
            SharedKind::AtomicArray { prim, len } => Ty::Array(Box::new(parse_ty(prim)), render(len)),
        };
        let v = e.typed_tokens(&s.init, &ty, s.line)?;
        e.state.globals.insert(s.name.clone(), v);
        if matches!(s.kind, SharedKind::Mutex { .. }) {
            let free = e.terms.bool(false);
            e.state.globals.insert(held(&s.name), Val::Bool(free));
        }
    }
    for a in &program.auxes {
        let ty = parse_ty(&render(&a.ty));
        let v = e.typed_tokens(&a.init, &ty, a.line).unwrap_or_else(|r| Val::Opaque(format!("`{}`, which starts as {}", a.name, r.what)));
        e.state.globals.insert(a.name.clone(), v);
    }
    let sites = std::mem::take(&mut e.sites);
    for k in 0..e.state.slots.len() {
        let set = e.state.slots[k].set;
        for (name, ty) in &types[set] {
            let v = e.zero(ty, name);
            e.state.slots[k].locals.insert(name.clone(), v);
        }
        if let Some((var, _, _)) = &program.procs[set].index {
            let index = e.state.slots[k].index;
            e.state.slots[k].locals.insert(var.clone(), Val::Int { signed: false, t: index });
        }
        for name in tallied {
            let Val::Int { signed, t } = e.state.globals[name] else { continue };
            let w = e.terms.width(t);
            let zero = e.terms.bv(w, 0);
            e.state.slots[k].locals.insert(tally(name), Val::Int { signed, t: zero });
        }
    }
    Ok((e.state, sites))
}

pub fn held(lock: &str) -> String {
    format!("{lock} is locked")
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
        Val::Opaque(what) => Val::Opaque(what.clone()),
        other => Val::Opaque(format!("the value `{other:?}` of `{name}`")),
    }
}

struct Run<'r, 'a> {
    world: &'r World,
    locations: &'r [Location<'a>],
    types: &'r BTreeMap<String, Ty>,
    tallied: &'r [String],
    index_var: Option<&'r String>,
    slot: usize,
}

struct Path {
    at: usize,
    when: Vec<T>,
    state: State,
    visits: BTreeMap<usize, usize>,
}

impl Run<'_, '_> {
    fn transition(&self, terms: &mut Terms, state: &State, from: usize) -> Result<Option<Transition>> {
        let mut e = Eval::new(self.world, terms, state.clone());
        e.me = Some(self.slot);
        let here = e.terms.bv(16, from as u64);
        let mover = &state.slots[self.slot];
        let base = vec![mover.exists, e.terms.eq(mover.pc, here)];
        e.state.slots[self.slot].pc = here;
        let location = &self.locations[from];
        e.guards.clone_from(&location.guards);
        let mut when = Vec::new();
        self.head(&mut e, location, &mut when)?;
        let mut pending = vec![Path { at: from, when, state: std::mem::take(&mut e.state), visits: BTreeMap::new() }];
        let mut ended: Vec<(Vec<T>, State)> = Vec::new();
        let mut seen = 0;
        while let Some(mut path) = pending.pop() {
            seen += 1;
            if seen > PATHS {
                return refuse(location.line, "a step with too many paths");
            }
            let l = &self.locations[path.at];
            let visits = path.visits.entry(path.at).or_default();
            *visits += 1;
            if *visits > 64 {
                return refuse(l.line, "a loop that can repeat without an interleaving point");
            }
            e.state = path.state;
            e.guards.clone_from(&l.guards);
            e.path.clone_from(&path.when);
            for code in &l.code {
                self.code(&mut e, code)?;
            }
            let mut arrive = |e: &mut Eval<'_>, to: usize, when: Vec<T>, state: State, visits: BTreeMap<usize, usize>| {
                if to == self.locations.len() || self.locations[to].boundary {
                    let mut state = state;
                    state.slots[self.slot].pc = e.terms.bv(16, to as u64);
                    ended.push((when, state));
                } else {
                    pending.push(Path { at: to, when, state, visits });
                }
            };
            match &l.term {
                Term::Open => {}
                Term::Done => {
                    let state = std::mem::take(&mut e.state);
                    arrive(&mut e, self.locations.len(), path.when, state, path.visits);
                }
                Term::Goto(to) => {
                    let state = std::mem::take(&mut e.state);
                    arrive(&mut e, *to, path.when, state, path.visits);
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
                        when.push(cond);
                        arrive(&mut e, to, when, state.clone(), path.visits.clone());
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
        let Some((guard, next)) = merged else { return Ok(None) };
        let moved = next.slots.iter().zip(&state.slots).any(|(a, b)| self.fixed(a) != self.fixed(b));
        if moved {
            return refuse(location.line, "a write to the process index");
        }
        let mut when = base;
        when.push(guard);
        when.append(&mut e.facts);
        Ok(Some(Transition { slot: self.slot, from, when, next, sites: e.sites }))
    }

    fn fixed(&self, slot: &Slot) -> Option<T> {
        match slot.locals.get(self.index_var?) {
            Some(Val::Int { t, .. }) => Some(*t),
            _ => None,
        }
    }

    fn head(&self, e: &mut Eval<'_>, l: &Location<'_>, when: &mut Vec<T>) -> Result<()> {
        let line = l.line;
        match &l.head {
            Head::None => Ok(()),
            Head::Lock { lock, until } => {
                let Val::Bool(taken) = e.state.globals[&held(lock)] else { unreachable!() };
                when.push(e.terms.not(taken));
                e.path.clone_from(when);
                if let Some(until) = until {
                    let v = e.tokens(until, line)?;
                    when.push(e.truth(v, line)?);
                    e.path.clone_from(when);
                }
                let yes = e.terms.bool(true);
                e.state.globals.insert(held(lock), Val::Bool(yes));
                Ok(())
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
        let operand = |e: &mut Eval<'_>, tokens: &Tokens| e.tokens(tokens, line);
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
                let v = operand(e, value)?;
                write(e, v)?;
                Ok(Val::Unit)
            }
            Op::Swap { value, .. } => {
                let v = operand(e, value)?;
                write(e, v)?;
                Ok(current)
            }
            Op::Fetch { kind, value, .. } => {
                let v = operand(e, value)?;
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
                let (old, new) = (operand(e, old)?, operand(e, new)?);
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

    fn code(&self, e: &mut Eval<'_>, code: &Code<'_>) -> Result<()> {
        match code {
            Code::Stmt(s) => e.structured(s, true, self.types),
            Code::Unlock(lock) => {
                let no = e.terms.bool(false);
                e.state.globals.insert(held(lock), Val::Bool(no));
                Ok(())
            }
            Code::Start { var, from, to, line } => {
                let (from, to) = (e.tokens(from, *line)?, e.tokens(to, *line)?);
                e.set_local(var, from, *line)?;
                e.set_local(&format!("__end_{var}"), to, *line)
            }
            Code::Next { var, line } => {
                let old = e.tokens(&crate::sugar::toks(var, *line), *line)?;
                let new = e.binary("+", old, Val::Lit(1), *line)?;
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

fn like(e: &mut Eval<'_>, current: &Val, v: Val, line: u32) -> Result<Val> {
    match (current, v) {
        (Val::Int { signed, t }, Val::Lit(n)) => {
            let w = e.terms.width(*t);
            Ok(Val::Int { signed: *signed, t: e.terms.bv(w, n as u64) })
        }
        (_, Val::Opaque(what)) => refuse(line, what),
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
