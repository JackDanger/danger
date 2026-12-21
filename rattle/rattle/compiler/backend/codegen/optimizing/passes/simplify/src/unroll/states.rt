// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives a loop a second copy for a value that changes once, to a number, and then stays, as the
//! flag of `Iterator::chain` that says its first part is done. The edges that set the number lead
//! into the copy, so that each of the two loops has one state, and the next walks decide its tests.

mod machines;
mod spent;

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Climbing use AreIn, Climbed };
ghost { from Rattle.simplify.specs.Bounds.Copying use EntryFits, Grew, InOrderIf };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from std.Option use Option as Std_Option_ };

use crate::analyses::Analyses;
use crate::analyses::climb::{Climb, Edge};
use crate::analyses::marks::Marks;
use crate::blocks::{in_order, input_from, way_to};
use crate::branches::copies::{has_room, may_grow, redirect};
use crate::sink::dominates;
use crate::ssa::roles::{Role, Roles};
use crate::unroll::copying::{copy_block, set_end};
use crate::unroll::counted::Tables;
use crate::unroll::inputs::number_in;
use crate::unroll::measure::def;
use crate::unroll::peel::{Loop, Twins, mark_short};
use crate::unroll::unswitch::{close, is_passed};
use crate::values::eval;
use check_reshape::Origin;
use ids::Label;
use mid::{BLOCKS, Cond, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::operand::{reg, same};

/// The most blocks and instructions of a loop that is copied.
const MAX_COST: u32 = 160;

/// The most edges that set the number.
pub const SETTERS: usize = 16;

/// How many joins the value may pass on its way round, the loop's head among them.
pub const MAX_JOINS: usize = 5;

/// What says where each register is written.
#[derive(Drop)]
pub struct StateWriters<'a> {
    pub roles: &'a Roles,
    pub rows: &'a Tables,
}

/// A phi register, and the register that reads it.
#[derive(Clone, Copy)]
pub struct State {
    pub phi: Reg,
    pub result: Reg,
}

/// How the value changes: the blocks in `from` set it to `number` on their edges to `to`.
#[derive(Drop)]
struct Change {
    from: [Label; SETTERS],
    len: usize,
    to: Label,
    number: u64,
    /// Some way round does not set the number.
    stays: bool,
    /// The head's test, where the value is taken for a count that stays once it has run out, as in
    /// the iterator of a ring.
    arms: Option<Arms>,
}

/// Where the head's test leads when the value is `number`, and when it is not.
#[derive(Clone, Copy)]
struct Arms {
    at: Label,
    past: Label,
    number: u64,
}

/// The arms of a test for one number, if each starts a way of its own in the loop.
fn arms_of(turns: &Loop, state: State) -> Option<Arms>
    requires { Turns turns.now }
{
    let block = turns.f.blocks[turns.head.id as usize];
    let term = block.term;
    let Term::Branch {
        test: Test::Int {
            cond,
            lhs,
            rhs: Operand::Imm { bits: number },
            ..
        },
        yes,
        no,
    } = term
    else {
        return None;
    };
    if !same(lhs, reg(state.result)) || !starts_way(turns, yes) || !starts_way(turns, no) {
        return None;
    }
    let (at, past) = match cond {
        Cond::Eq => (yes, no),
        Cond::Ne => (no, yes),
        _ => return None,
    };
    Some(Arms { at, past, number })
}

fn starts_way(turns: &Loop, b: Label) -> bool
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    in_order(g, b) && turns.has(b) && g.npreds(b) == 1
}

/// The number that the test above the block found the state to be.
fn found_at(turns: &Loop, c: &Change, b: Label) -> Option<u64> {
    let arms = c.arms?;
    if dominates(turns.analyses, arms.at, b) {
        Some(arms.number)
    } else {
        None
    }
}

/// Whether the block runs only where the state is not the number, so that what it hands on does not
/// reach the second loop's turns.
fn is_past(turns: &Loop, c: &Change, b: Label) -> bool {
    match c.arms {
        Some(arms) => dominates(turns.analyses, arms.past, b),
        None => false,
    }
}

/// Whether the block runs only past the arm of the head's test to which the number leads, so that
/// the number changes nothing.
fn is_restated(turns: &Loop, state: State, b: Label, number: u64) -> bool
    requires { Turns turns.now }
{
    let term = turns.f.blocks[turns.head.id as usize].term;
    match machines::decided(turns.f, &term, state.result, number) {
        Some(arm) => starts_way(turns, arm) && dominates(turns.analyses, arm, b),
        None => false,
    }
}

impl Change {
    fn none(to: Label) -> Change {
        Change {
            from: [to; SETTERS],
            len: 0,
            to,
            number: 0,
            stays: false,
            arms: None,
        }
    }

    /// Returns whether the edge agrees with those before it.
    fn note(&mut self, from: Label, to: Label, number: u64) -> bool {
        if self.len >= SETTERS || (self.len > 0 && (number != self.number || to.id != self.to.id)) {
            return false;
        }
        self.from[self.len] = from;
        self.len += 1;
        self.to = to;
        self.number = number;
        true
    }
}

/// Adds the ways into the register's block, if it is a phi register and the climb is not at its
/// end. Returns whether it did.
pub fn enter(g: &Graph, roles: &Roles, phi: Reg, ways: &mut Climb<State, MAX_JOINS>) -> bool
    requires { Linked g.now × AreIn g.now ways.old.joins }
    ensures { Climbed g.now ways.old.joins ways.old.left ways.new.joins ways.new.left }
{
    let Role::Phi { block, result, .. } = roles.of[phi.id as usize % REGS] else {
        return false;
    };
    if !ways.may_enter() || !in_order(g, block) {
        return false;
    }
    ways.enter(block, g.npreds(block), State { phi, result });
    true
}

/// The register that the operand is read from.
pub fn read_from(f: &Func, rows: &Tables, a: Operand) -> Option<Reg>
    requires { Good f.now }
{
    let Operand::Reg { reg: read } = a else {
        return None;
    };
    match def(f, rows, read) {
        Inst::Move {
            src: Operand::Reg { reg },
            ..
        } => Some(reg),
        _ => None,
    }
}

/// Follows what the loop's blocks hand to the state, through other phi registers. Returns whether
/// each is the state or one number, but for a block past a count's test, which may hand on
/// anything.
fn trace(turns: &Loop, w: &StateWriters, state: State, c: &mut Change) -> bool
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    let mut ways = Climb::new();
    if !enter(g, w.roles, state.phi, &mut ways) {
        return false;
    }
    while let Some(Edge { from, to, value }) = ways.next(g) {
        if !turns.has(from) {
            continue;
        }
        let Some(input) = input_from(turns.f, from, value.phi) else {
            return false;
        };
        let known = if same(input, reg(state.result)) {
            found_at(turns, c, from)
        } else {
            number_in(turns.f, w.rows, input)
        };
        let is_kept = same(input, reg(state.result)) || same(input, reg(value.result));
        let agrees = match known {
            Some(number) if c.arms.is_none() && is_restated(turns, state, from, number) => {
                c.stays = true;
                true
            }
            Some(number) => c.note(from, to, number),
            None if is_kept || is_past(turns, c, from) => {
                c.stays = true;
                true
            }
            None => match read_from(turns.f, w.rows, input) {
                Some(phi) => enter(g, w.roles, phi, &mut ways),
                None => false,
            },
        };
        if !agrees {
            return false;
        }
    }
    true
}

/// The one block outside the loop that leads to its head.
pub fn entry_of(turns: &Loop) -> Option<Label>
    requires { Turns turns.now }
    ensures { InOrderIf turns.now.analyses.now.graph result }
{
    let g = &turns.analyses.graph;
    let mut found = None;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        if turns.has(from) {
            continue;
        }
        if let Some(_) = found {
            return None;
        }
        found = Some(from);
    }
    found
}

/// The test that the head makes of the state, written to read the phi register, and whether it
/// holds at the number.
#[derive(Clone, Copy)]
struct Gate {
    test: Test,
    holds: bool,
}

fn gate_of(turns: &Loop, state: State, number: u64) -> Option<Gate>
    requires { Turns turns.now }
{
    let block = turns.f.blocks[turns.head.id as usize];
    let term = block.term;
    let Term::Branch {
        test: Test::Int {
            cond,
            w,
            lhs,
            rhs: Operand::Imm { bits },
        },
        ..
    } = term
    else {
        return None;
    };
    if !same(lhs, reg(state.result)) {
        return None;
    }
    let test = Test::Int {
        cond,
        w,
        lhs: reg(state.phi),
        rhs: Operand::Imm { bits },
    };
    let holds = eval::compare(cond, w, number, bits);
    Some(Gate { test, holds })
}

/// How a run comes into the two loops.
#[derive(Clone, Copy)]
enum Entry {
    /// The value starts as another number, so the first loop comes first.
    First,
    /// It may start as any number, so a test at the entry picks the loop.
    Picked { entry: Label, gate: Gate },
    /// The entry joins two numbers, so a copy of it for the way from `from` leads to the second.
    Joined { entry: Label, from: Label },
}

/// The most rows of an entry that is copied.
const MAX_ENTRY: u32 = 24;

/// The way into the entry that gives `start` the number, if the one other way gives another.
fn way_with(
    turns: &Loop,
    w: &StateWriters,
    entry: Label,
    start: Operand,
    number: u64,
) -> Option<Label>
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph entry.id }
{
    let g = &turns.analyses.graph;
    let phi = read_from(turns.f, w.rows, start)?;
    if g.npreds(entry) != 2 || turns.f.blocks[entry.id as usize].insts.len > MAX_ENTRY {
        return None;
    }
    let (one, other) = (g.pred(entry, 0), g.pred(entry, 1));
    if one.id as usize >= turns.f.nblocks || other.id as usize >= turns.f.nblocks {
        return None;
    }
    let first = number_in(turns.f, w.rows, input_from(turns.f, one, phi)?)?;
    let second = number_in(turns.f, w.rows, input_from(turns.f, other, phi)?)?;
    if first == second || (first != number && second != number) {
        return None;
    }
    Some(if first == number { one } else { other })
}

fn way_in(turns: &Loop, w: &StateWriters, state: State, c: &Change) -> Option<Entry>
    requires { Turns turns.now }
    ensures { EntryFits result }
{
    let entry = entry_of(turns)?;
    let start = input_from(turns.f, entry, state.phi)?;
    if let Some(number) = number_in(turns.f, w.rows, start) {
        return if number == c.number {
            None
        } else {
            Some(Entry::First)
        };
    }
    let Term::Jump { .. } = turns.f.blocks[entry.id as usize].term else {
        let from = way_with(turns, w, entry, start, c.number)?;
        return Some(Entry::Joined { entry, from });
    };
    if !c.stays {
        return None;
    }
    let gate = gate_of(turns, state, c.number)?;
    Some(Entry::Picked { entry, gate })
}

fn lead_to(out: &mut Func, c: &Change, copies: &Twins)
    requires { Sized out.old × EndsIn out.old }
    ensures { Grew out.old out.new }
{
    for k in 0..c.len {
        let from = c.from[k % SETTERS];
        if (from.id as usize) < out.nblocks {
            redirect(out, from, c.to, copies.copy[c.to.id as usize % BLOCKS]);
        }
    }
}

/// Ends the turn that sets the number in a copy of its own, which goes on to `next`, so that the
/// second loop is entered at its head alone.
fn lead_by_turn(
    turns: &Loop,
    out: &mut Func,
    origins: &mut [Origin],
    last: &mut Twins,
    c: &Change,
    next: Label,
)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    last.clear(turns.f);
    turns.copy_turn(out, origins, last);
    let g = &turns.analyses.graph;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        let copy = last.copy[from.id as usize];
        if turns.has(from) && (copy.id as usize) < out.nblocks {
            redirect(out, copy, turns.head, next);
        }
    }
    lead_to(out, c, last);
}

/// Whether the second loop has one entry where the edges that set the number lead straight into it:
/// they lead to its head, or nothing else enters it and each turn passes the block that they lead
/// to.
fn may_enter_at_change(turns: &Loop, c: &Change, way: Entry) -> bool
    requires { Turns turns.now }
{
    match way {
        Entry::First => in_order(&turns.analyses.graph, c.to) && is_passed(turns, c.to),
        Entry::Picked { .. } | Entry::Joined { .. } => c.to.id == turns.head.id,
    }
}

/// Gives the way from `from` a copy of the entry, which leads to `second`.
fn part_entry(
    turns: &Loop,
    out: &mut Func,
    origins: &mut [Origin],
    entry: Label,
    from: Label,
    second: Label,
)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let copy = Label {
        id: out.nblocks as u32,
    };
    if entry.id as usize >= turns.f.nblocks {
        return;
    }
    copy_block(turns.f, out, origins, entry);
    if (copy.id as usize) < out.nblocks && (from.id as usize) < out.nblocks {
        redirect(out, copy, turns.head, second);
        redirect(out, from, entry, copy);
    }
}

fn split(
    turns: &Loop,
    out: &mut Func,
    origins: &mut [Origin],
    twins: &mut Twins,
    last: &mut Twins,
    c: &Change,
    way: Entry,
)
    requires {
        Turns turns.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × EntryFits (Std_Option_.some way)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    turns.copy_turn(out, origins, twins);
    close(turns, out, twins);
    let second = twins.copy[turns.head.id as usize];
    if may_enter_at_change(turns, c, way) {
        lead_to(out, c, twins);
    } else {
        lead_by_turn(turns, out, origins, last, c, second);
    }
    if let Entry::Joined { entry, from } = way {
        return part_entry(turns, out, origins, entry, from, second);
    }
    let Entry::Picked { entry, gate } = way else {
        return;
    };
    let old = way_to(out, origins, turns.head);
    let new = way_to(out, origins, second);
    let (yes, no) = if gate.holds { (new, old) } else { (old, new) };
    let test = gate.test;
    set_end(out, entry, Term::Branch { test, yes, no });
}

fn traced(turns: &Loop, w: &StateWriters, state: State, arms: Option<Arms>) -> Option<Change>
    requires { Turns turns.now }
{
    let mut c = Change {
        from: [turns.head; SETTERS],
        len: 0,
        to: turns.head,
        number: 0,
        stays: false,
        arms,
    };
    if trace(turns, w, state, &mut c) {
        Some(c)
    } else {
        None
    }
}

/// How the value changes, as a flag or else as a count.
fn change_of(turns: &Loop, w: &StateWriters, state: State) -> Option<Change>
    requires { Turns turns.now }
{
    if let Some(c) = traced(turns, w, state, None) {
        return Some(c);
    }
    let arms = arms_of(turns, state)?;
    let c = traced(turns, w, state, Some(arms))?;
    if c.number == arms.number {
        Some(c)
    } else {
        None
    }
}

fn split_machine(
    turns: &Loop,
    w: &StateWriters,
    state: State,
    out: &mut Func,
    origins: &mut [Origin],
    twins: &mut Twins,
    last: &mut Twins,
    runs: &mut Marks,
) -> bool
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    if let Some(m) = machines::found(turns, w, state, runs) {
        return machines::split(turns, &m, out, origins, twins);
    }
    if let Some(found) = spent::found(turns, w, state) {
        return spent::split(turns, &found, out, origins, twins, last);
    }
    let Some(c) = machines::passing(turns, w, state, runs) else {
        return false;
    };
    if !turns.costs_at_most(twins, MAX_COST) {
        return false;
    }
    lead_by_turn(turns, out, origins, last, &c, turns.head);
    true
}

/// Copies the loop if the phi is such a state. Returns whether it did.
fn split_on(
    turns: &Loop,
    w: &StateWriters,
    state: State,
    out: &mut Func,
    origins: &mut [Origin],
    twins: &mut Twins,
    last: &mut Twins,
    runs: &mut Marks,
) -> bool
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let Some(c) = change_of(turns, w, state) else {
        return split_machine(turns, w, state, out, origins, twins, last, runs);
    };
    if !turns.tests(state.result) {
        return false;
    }
    // An edge into a loop inside this one would give that loop a second entry.
    if c.len == 0 || c.to.id >= BLOCKS as u32 || !turns.analyses.loops.is_in(turns.head, c.to) {
        return false;
    }
    let Some(way) = way_in(turns, w, state, &c) else {
        return false;
    };
    if !turns.costs_at_most(twins, MAX_COST) {
        return false;
    }
    split(turns, out, origins, twins, last, &c, way);
    true
}

/// Whether some phi of a short loop is such a state. Marks those loops for `split_loops`.
pub fn finds(
    f: &Func,
    analyses: &Analyses,
    w: &StateWriters,
    twins: &mut Twins,
    runs: &mut Marks,
) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    // The copies of a larger function have no room.
    if !may_grow(f) {
        return false;
    }
    mark_short(f, analyses, twins, MAX_COST);
    for r in 0..f.nregs {
        let Role::Phi {
            block: head,
            result,
            ..
        } = w.roles.of[r]
        else {
            continue;
        };
        if !in_order(&analyses.graph, head) || !twins.short[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let phi = Reg { id: r as u32 };
        let state = State { phi, result };
        if change_of(&turns, w, state).is_some() && turns.tests(result) {
            return true;
        }
        if machines::found(&turns, w, state, runs).is_some()
            || machines::passing(&turns, w, state, runs).is_some()
            || spent::found(&turns, w, state).is_some()
        {
            return true;
        }
    }
    false
}

/// Copies loops in `out`, a copy of `f`. Returns whether it copied any.
pub fn split_loops<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    w: &StateWriters,
    twins: &mut Twins,
    last: &mut Twins,
    runs: &mut Marks,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    twins.clear(f);
    let mut any = false;
    for r in 0..f.nregs {
        let Role::Phi {
            block: head,
            result,
            ..
        } = w.roles.of[r]
        else {
            continue;
        };
        let fits = has_room(out);
        if !fits || !in_order(&analyses.graph, head) || !twins.short[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let phi = Reg { id: r as u32 };
        any |= split_on(
            &turns,
            w,
            State { phi, result },
            out,
            origins,
            twins,
            last,
            runs,
        );
    }
    any
}
