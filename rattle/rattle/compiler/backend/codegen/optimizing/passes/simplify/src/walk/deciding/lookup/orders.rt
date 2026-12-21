// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proposes selects for a comparison that answers less, equal or greater, and for the tests below
//! it that only pick by the answer. Only `pick` and `pick_case` write lines, from what is in scope.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Variants use a_link_row };
ghost {
  from Rattle.simplify.specs.Walk.Lookup use
    Emits, InScope, Kept as Kept_, LookOk, MergeIn, Proposes, TargetIn, TestIn, Wrote, read_by
};
ghost {
  from Rattle.simplify.specs.Walk.Pending use
    Leads, Ready as Ready_, ToIn, UnmarkedIn, arms, proposing, proposing_levels
};
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Values use ValuesOk, name_at, writer_at };
ghost { from Rattle.simplify_theory.specs.Uses use All, lhs, rhs };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::blocks::in_order;
use crate::edit::renamed_test;
use crate::link::Link;
use crate::ssa::roles::{Role, Roles};
use crate::values::known;
use crate::walk::deciding::lookup::arms::moved_to;
use crate::walk::deciding::lookup::chain::tested_by;
use crate::walk::deciding::lookup::region::MAX_DEPTH;
use crate::walk::deciding::lookup::{HINTS, Hint, Tables, region, uses};
use crate::walk::deciding::picked;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::phis;
use crate::walk::tables::value_table::Expr;
use crate::walk::tables::values::{Values, def};
use ids::{Class, Label};
use machine::Width;
use mid::{Cond, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::operand::{imm, reg, same};
use mid_func::regs::{edge, edges};
use shallow::{FixedStack, Nested, run};
use stack::Step;

/// How far back the log is read.
const MAX_ROWS: usize = 64;

fn is_logged(v: &Values, x: Operand) -> bool
    requires { ValuesOk v.now }
    ensures { T result → Kept_ v.now x }
{
    let mut at = v.nlog;
    while at > 0 && v.nlog - at < MAX_ROWS {
        at -= 1;
        if v.is_kept(at, x) {
            return true;
        }
    }
    false
}

fn has_writer(v: &Values, r: Reg) -> bool
    requires { r.id < REGS }
    ensures { T result → (row : ℕ) × (writer_at v.now r.id ≡ a_link_row row) }
{
    let link = v.writer[r.id as usize];
    match link {
        Link::Row { .. } => true,
        Link::End => false,
    }
}

fn name_of(v: &Values, r: Reg) -> Operand
    requires { r.id < REGS }
    ensures { result ≡ Operand.Reg (name_at v.now r.id) }
{
    reg(v.names[r.id as usize])
}

/// The number of the phi that the operand names.
fn phi_of(roles: &Roles, x: Operand) -> Option<u32> {
    let Operand::Reg { reg: r } = x else {
        return None;
    };
    match roles.of[r.id as usize % REGS] {
        Role::Phi { nth, .. } => Some(nth),
        Role::Value => None,
    }
}

/// Whether the operand can be read at the end of the walk's block.
fn stands(w: &Walk, x: Operand) -> bool
    requires { WalkOk w.now }
    ensures { T result → InScope w.now x }
{
    let r = match x {
        Operand::Imm { bits: _bits } => return true,
        Operand::Reg { reg } => reg,
    };
    if r.id as usize >= w.out.nregs {
        return false;
    }
    if is_logged(&w.t.values, x) {
        return true;
    }
    if !phis::is_above(&w.analyses.dom, &w.t.values, w.f.nregs, w.block, x) {
        return false;
    }
    has_writer(&w.t.values, r)
}

/// A choice of words, not yet written.
#[derive(Clone, Copy)]
struct Choice {
    test: Test,
    yes: Operand,
    no: Operand,
}

fn sides_of(test: Test) -> (Operand, Operand)
    ensures { (result.0 ≡ lhs test) × (result.1 ≡ rhs test) }
{
    match test {
        Test::Int { lhs, rhs, .. } => (lhs, rhs),
        Test::Float { lhs, rhs, .. } => (reg(lhs), reg(rhs)),
    }
}

/// The test, asked of other operands.
fn asked_of(test: Test, lhs: Operand, rhs: Operand) -> Option<Test> {
    match (test, lhs, rhs) {
        (Test::Int { cond, w, .. }, _, _) => Some(Test::Int { cond, w, lhs, rhs }),
        (Test::Float { cond, f, .. }, Operand::Reg { reg: lhs }, Operand::Reg { reg: rhs }) => {
            Some(Test::Float { cond, f, lhs, rhs })
        }
        (Test::Float { .. }, _, _) => None,
    }
}

impl Choice {
    fn stands(self, w: &Walk) -> bool
        requires { WalkOk w.now }
        ensures { T result → All (InScope w.now) (read_by self) }
    {
        let (lhs, rhs) = sides_of(self.test);
        if !stands(w, lhs) || !stands(w, rhs) || !stands(w, self.yes) {
            return false;
        }
        stands(w, self.no)
    }

    /// Writes the choice with its test unchanged: a switch's arms can decide only a test of its
    /// key.
    fn write(self, w: &mut Walk) -> Operand
        requires { WalkOk w.old × All (Live (out_of w.old)) (read_by self) }
        ensures { Emits w.old w.new (read_by self) (result ∷ []) }
    {
        let test = self.test;
        if same(self.yes, imm(1)) && same(self.no, imm(0)) {
            return w.value(Dest::Fresh, Expr::Set { test }, known::range(0, 1));
        }
        picked::choose(w, test, self.yes, self.no)
    }
}

/// Writes the choice with its test simplified as the walk will simplify the branch's, so that the
/// arms decide it.
fn pick(w: &mut Walk, c: Choice) -> Option<Operand>
    requires { WalkOk w.old }
    ensures { Wrote w.old w.new }
{
    if !c.stands(w) {
        return None;
    }
    let value = picked::select_new(w, c.test, c.yes, c.no);
    w.keep(value);
    Some(value)
}

fn pick_case(w: &mut Walk, c: Choice) -> Option<Operand>
    requires { WalkOk w.old }
    ensures { Wrote w.old w.new }
{
    if same(c.yes, c.no) {
        return Some(c.yes);
    }
    if !c.stands(w) {
        return None;
    }
    let value = c.write(w);
    w.keep(value);
    Some(value)
}

/// The ways into `merge`, and one of its phi registers.
#[derive(Clone, Copy)]
struct Target {
    merge: Label,
    phi: Reg,
}

/// The number that the one way into the block gives the phi, as after a test that the first walk
/// decided.
fn passed_on(f: &Func, g: &Graph, at: Label, phi: Operand) -> Option<Operand>
    requires { Good f.now × Flowing f.now g.now × Live f.now phi }
{
    let Operand::Reg { reg: r } = phi else {
        return None;
    };
    if !in_order(g, at) || g.npreds(at) != 1 {
        return None;
    }
    match moved_to(f, g.pred(at, 0), r) {
        Operand::Imm { bits } => Some(imm(bits)),
        Operand::Reg { .. } => None,
    }
}

/// What the operand, as block `at` reads it, is at the end of the walk's block.
fn source(w: &Walk, look: &Tables, at: Label, x: Operand) -> Option<Operand>
    requires {
        WalkOk w.now
        × Good w.now.f.now
        × LookOk look.now
        × (at.id < w.now.f.now.nblocks)
        × Live w.now.f.now x
    }
{
    let Operand::Reg { reg: r } = x else {
        return Some(x);
    };
    let from = moved_to(w.f, at, r);
    if let Some(nth) = phi_of(w.roles, from) {
        if at.id != w.block.id {
            if let Some(number) = passed_on(w.f, &w.analyses.graph, at, from) {
                return Some(number);
            }
            return look.value_for(nth);
        }
    }
    Some(name_of(&w.t.values, r))
}

fn case(cond: Cond, on: Operand, key: u64, yes: Operand, no: Operand) -> Choice {
    let test = Test::Int {
        cond,
        w: Width::W64,
        lhs: on,
        rhs: imm(key),
    };
    Choice { test, yes, no }
}

/// The choice among three values, by one test where two are the same.
fn pick_of_three(w: &mut Walk, on: Operand, keys: [u64; 3], of: [Operand; 3]) -> Option<Operand>
    requires { WalkOk w.old }
    ensures { Wrote w.old w.new }
{
    if same(of[0], of[2]) {
        return pick_case(w, case(Cond::Ne, on, keys[1], of[0], of[1]));
    }
    if same(of[0], of[1]) {
        return pick_case(w, case(Cond::Ne, on, keys[2], of[0], of[2]));
    }
    let rest = pick_case(w, case(Cond::Eq, on, keys[1], of[1], of[2]))?;
    pick_case(w, case(Cond::Eq, on, keys[0], of[0], rest))
}

fn pick_by_test(
    w: &mut Walk,
    look: &Tables,
    at: Label,
    yes: Operand,
    no: Operand,
) -> Option<Operand>
    requires { WalkOk w.old × Good w.old.f.now × LookOk look.now × (at.id < w.old.f.now.nblocks) }
    ensures { Wrote w.old w.new }
{
    let term = w.f.blocks[at.id as usize].term;
    let Term::Branch { test, .. } = term else {
        return None;
    };
    let (lhs, rhs) = sides_of(test);
    let (a, b) = (source(w, look, at, lhs)?, source(w, look, at, rhs)?);
    let test = asked_of(test, a, b)?;
    pick(w, Choice { test, yes, no })
}

fn pick_by_key(w: &mut Walk, look: &Tables, at: Label, of: [Operand; 3]) -> Option<Operand>
    requires { WalkOk w.old × Good w.old.f.now × LookOk look.now × (at.id < w.old.f.now.nblocks) }
    ensures { Wrote w.old w.new }
{
    let term = w.f.blocks[at.id as usize].term;
    let Term::Switch { on, cases, .. } = term else {
        return None;
    };
    if cases.len != 3 {
        return None;
    }
    let key = source(w, look, at, reg(on))?;
    let rows = &w.f.cases;
    let first = cases.first as usize;
    let keys = [rows[first].key, rows[first + 1].key, rows[first + 2].key];
    pick_of_three(w, key, keys, of)
}

/// Whether the value may be picked by selects: a switch has no other way to lose its branches, and
/// a branch between larger values is left to `diamonds`.
fn is_ours(w: &Walk, at: Label, value: Operand) -> bool
    requires { WalkOk w.now × (at.id < w.now.f.now.nblocks) × Live (out_of w.now) value }
{
    match w.f.blocks[at.id as usize].term {
        Term::Switch { .. } => true,
        _ => w.t.values.known_of(value).fits(Width::W8),
    }
}

/// Marks the phi with a hint for the value, and returns whether it did.
fn hint(w: &mut Walk, look: &mut Tables, at: Label, nth: u32, value: Operand) -> bool
    requires { WalkOk w.old × LookOk look.old × (at.id < w.old.f.now.nblocks) }
    ensures { Wrote w.old w.new × LookOk look.new }
{
    let Operand::Reg { reg: key } = value else {
        return false;
    };
    if look.nhints == HINTS || !stands(w, value) || !is_ours(w, at, value) {
        return false;
    }
    // `agrees::stands` reads a row for the key and one for the value.
    let row = w.t.values.nlog;
    w.keep(value);
    w.keep(value);
    look.mark(nth);
    look.push(Hint {
        key,
        end: 0,
        picked: value,
        value,
        at: row,
    });
    true
}

/// The register that the row moves from.
fn moved_from(f: &Func, row: u32) -> Option<Reg>
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { TestIn f.now result }
{
    let Inst::Move { src, .. } = f.insts[row as usize] else {
        return None;
    };
    match src {
        Operand::Reg { reg } => Some(reg),
        Operand::Imm { .. } => None,
    }
}

/// A phi with no hint yet, and the line of its block after the one that reads it.
#[derive(Clone, Copy)]
struct Unmarked {
    to: Target,
    nth: u32,
    next: u32,
}

fn unmarked(w: &Walk, look: &Tables, merge: Label, from: u32) -> Option<Unmarked>
    requires { Good w.now.f.now × LookOk look.now × (merge.id < w.now.f.now.nblocks) }
    ensures { UnmarkedIn w.now.f.now from result }
{
    let insts = w.f.blocks[merge.id as usize].insts;
    for k in from..insts.len {
        if let Some(phi) = moved_from(w.f, insts.first + k) {
            if let Some(nth) = phi_of(w.roles, reg(phi)) {
                if let None = look.marked(nth) {
                    let (to, next) = (Target { merge, phi }, k + 1);
                    return Some(Unmarked { to, nth, next });
                }
            }
        }
    }
    None
}

/// The ways from `at` to the target, which may each pass `depth` blocks.
#[derive(Clone, Copy)]
struct Ways {
    at: Label,
    to: Target,
    depth: u32,
}

/// Asks what the phi takes on the ways, from the start of their block or from its end.
#[derive(Clone, Copy)]
enum Task {
    Given(Ways),
    Chosen(Ways),
}

/// What a value is for: an arm of a choice, or a phi where the ways first meet.
#[derive(Clone, Copy)]
enum Waiting {
    First(Ways),
    Second(Ways, Operand),
    Third(Label, Operand, Operand),
    Phi(Ways, Unmarked),
}

type Next = Step<Task, Waiting, Option<Operand>>;

fn given(w: &Walk, look: &Tables, ways: Ways) -> Next
    requires { Ready_ w.now look.now × ToIn w.now.f.now ways }
    ensures { Leads w.now.f.now (2 * ways.depth) 0 result }
{
    let Ways { at, to, depth } = ways;
    if depth == 0 {
        return Step::Done(None);
    }
    let depth = depth - 1;
    let on = Ways { at, to, depth };
    if let Term::Jump { to: next } = w.f.blocks[at.id as usize].term {
        if next.id != to.merge.id {
            return Step::Tail(Task::Given(Ways { at: next, ..on }));
        }
        return Step::Done(source(w, look, at, moved_to(w.f, at, to.phi)));
    }
    let inner = region::first_meeting(w.f, w.analyses, at, to.merge);
    if inner.id == to.merge.id {
        return Step::Tail(Task::Chosen(on));
    }
    through(w, look, on, inner, 0)
}

/// Proposes for the phis of `inner`, where the ways first meet, and then goes on from there.
fn through(w: &Walk, look: &Tables, ways: Ways, inner: Label, from: u32) -> Next
    requires { Ready_ w.now look.now × ToIn w.now.f.now ways × (inner.id < w.now.f.now.nblocks) }
    ensures { Leads w.now.f.now (2 * ways.depth + 2) from result }
{
    match unmarked(w, look, inner, from) {
        Some(phi) => Step::Call(
            Task::Chosen(Ways { to: phi.to, ..ways }),
            Waiting::Phi(ways, phi),
        ),
        None => Step::Tail(Task::Given(Ways { at: inner, ..ways })),
    }
}

fn arms(f: &Func, at: Label) -> u32
    requires { Good f.now × (at.id < f.now.nblocks) }
    ensures { result ≡ arms f.now at }
{
    edges(&f.blocks[at.id as usize].term)
}

fn arm(f: &Func, ways: Ways, k: u32) -> Ways
    requires { Good f.now × ToIn f.now ways × (k < arms f.now ways.at) }
    ensures { ToIn f.now result × (result.depth ≡ ways.depth) }
{
    let at = edge(f, &f.blocks[ways.at.id as usize].term, k);
    Ways { at, ..ways }
}

fn chosen(f: &Func, ways: Ways) -> Next
    requires { Good f.now × ToIn f.now ways }
    ensures { Leads f.now (2 * ways.depth + 1) 0 result }
{
    if f.classes[ways.to.phi.id as usize] != Class::Int || arms(f, ways.at) < 2 {
        return Step::Done(None);
    }
    Step::Call(Task::Given(arm(f, ways, 0)), Waiting::First(ways))
}

#[derive(Drop)]
struct Proposing<'p, 'a> {
    w: &'p mut Walk<'a>,
    look: &'p mut Tables,
}

impl<'p, 'a> Nested<Task> for Proposing<'p, 'a> {
    type Frame = Waiting;

    type Value = Option<Operand>;

    ghost contract = { lifted proposing };

    ghost levels = { proposing_levels };

    fn start(&mut self, task: Task) -> Next {
        match task {
            Task::Given(ways) => given(self.w, self.look, ways),
            Task::Chosen(ways) => chosen(self.w.f, ways),
        }
    }

    fn resume(&mut self, frame: Waiting, value: Option<Operand>) -> Next {
        let Some(value) = value else {
            return Step::Done(None);
        };
        let f = self.w.f;
        match frame {
            Waiting::First(ways) => {
                Step::Call(Task::Given(arm(f, ways, 1)), Waiting::Second(ways, value))
            }
            Waiting::Second(ways, first) if arms(f, ways.at) == 2 => {
                Step::Done(pick_by_test(self.w, self.look, ways.at, first, value))
            }
            Waiting::Second(ways, first) => {
                Step::Call(
                    Task::Given(arm(f, ways, 2)),
                    Waiting::Third(ways.at, first, value),
                )
            }
            Waiting::Third(at, first, second) => {
                Step::Done(pick_by_key(self.w, self.look, at, [first, second, value]))
            }
            Waiting::Phi(ways, phi) => {
                if !hint(self.w, self.look, ways.at, phi.nth, value) {
                    return Step::Done(None);
                }
                through(self.w, self.look, ways, phi.to.merge, phi.next)
            }
        }
    }
}

/// One for the first choice, and two for each level below it: a phi and a choice.
const FRAMES: usize = 2 * MAX_DEPTH as usize + 1;

/// What the phi takes on the ways from the end of `at`.
fn taken(w: &mut Walk, look: &mut Tables, at: Label, to: Target) -> Option<Operand>
    requires { Ready_ w.old look.old × (at.id < w.old.f.now.nblocks) × TargetIn w.old.f.now to }
    ensures { Wrote w.old w.new × LookOk look.new }
{
    let depth = MAX_DEPTH;
    let frames = FixedStack::<_, FRAMES>::new();
    run(
        &mut Proposing { w, look },
        Task::Chosen(Ways { at, to, depth }),
        frames,
    )
}

/// Proposes for each phi of `merge`, where the ways from the end of `at` meet.
fn propose_phis(w: &mut Walk, look: &mut Tables, at: Label, merge: Label) -> bool
    requires {
        Ready_ w.old look.old × (at.id < w.old.f.now.nblocks) × (merge.id < w.old.f.now.nblocks)
    }
    ensures { Wrote w.old w.new × LookOk look.new }
{
    let mut from = 0;
    while let Some(phi) = unmarked(w, look, merge, from) {
        let Some(value) = taken(w, look, at, phi.to) else {
            return false;
        };
        if !hint(w, look, at, phi.nth, value) {
            return false;
        }
        from = phi.next;
    }
    true
}

/// Whether some edge brings the phi what was proposed above.
fn takes_answer(f: &Func, g: &Graph, roles: &Roles, v: &Values, look: &Tables, phi: Reg) -> bool
    requires { Good f.now × Flowing f.now g.now × LookOk look.now × (phi.id < f.now.nregs) }
{
    let Role::Phi { block, .. } = roles.of[phi.id as usize] else {
        return false;
    };
    if !in_order(g, block) {
        return false;
    }
    for k in 0..g.npreds(block) {
        if let Operand::Reg { reg: input } = moved_to(f, g.pred(block, k), phi) {
            if look.is_answer(name_of(v, input)) {
                return true;
            }
        }
    }
    false
}

/// Whether the value is read from a phi that takes an answer.
fn meets_answer(w: &Walk, look: &Tables, value: Operand) -> bool
    requires { WalkOk w.now × Good w.now.f.now × LookOk look.now × Live (out_of w.now) value }
{
    let Inst::Move { src, .. } = def(w.out, &w.t.values, value) else {
        return false;
    };
    match src {
        Operand::Reg { reg: phi } if (phi.id as usize) < w.f.nregs => {
            takes_answer(w.f, &w.analyses.graph, w.roles, &w.t.values, look, phi)
        }
        _ => false,
    }
}

/// Whether the block tests what was proposed above.
fn tests_answer(w: &Walk, look: &Tables) -> bool
    requires { WalkOk w.now × Good w.now.f.now × LookOk look.now }
{
    let term = w.f.blocks[w.block.id as usize].term;
    let Some(key) = tested_by(&term) else {
        return false;
    };
    if key.id as usize >= w.f.nregs {
        return false;
    }
    let named = name_of(&w.t.values, key);
    look.is_answer(named) || meets_answer(w, look, named)
}

/// Puts what the block's own test reads on the log, since an argument has no line that writes it.
fn keep_tested(w: &mut Walk)
    requires { WalkOk w.old × Good w.old.f.now × (w.old.block.id < w.old.f.now.nblocks) }
    ensures { Proposes w.old w.new × (w.new.f ≡ w.old.f) × (w.new.block ≡ w.old.block) }
{
    let Term::Branch { test, .. } = w.f.blocks[w.block.id as usize].term else {
        return;
    };
    let (lhs, rhs) = sides_of(renamed_test(&w.t.values.names, test));
    w.keep(lhs);
    w.keep(rhs);
}

/// Where the ways from the walk's block meet, if selects should pick what they do.
pub fn merge_below(w: &Walk, look: &Tables) -> Option<Label>
    requires { WalkOk w.now × Good w.now.f.now × LookOk look.now }
    ensures { MergeIn w.now.f.now result }
{
    let follows = tests_answer(w, look);
    if !follows && !region::compares(w.f, w.analyses, w.block) {
        return None;
    }
    let merge = region::meeting(w.f, w.analyses, w.block);
    if merge.id == w.block.id {
        return None;
    }
    if follows || uses::suits_selects(w.f, w.analyses, w.roles, w.block, merge) {
        Some(merge)
    } else {
        None
    }
}

pub fn propose(w: &mut Walk, look: &mut Tables, merge: Label)
    requires {
        WalkOk w.old
        × Good w.old.f.now
        × LookOk look.old
        × (merge.id < w.old.f.now.nblocks)
        × (w.old.block.id < w.old.f.now.nblocks)
    }
    ensures { Proposes w.old w.new × LookOk look.new }
{
    keep_tested(w);
    let block = w.block;
    let (hints, marks) = (look.nhints, look.nmarks);
    // The tests stay unless every phi has a value, so the others would be computed for nothing.
    if !propose_phis(w, look, block, merge) {
        look.nhints = hints;
        look.nmarks = marks;
    }
}
