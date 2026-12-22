// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a small loop that tests values which it does not change, and makes the test once, before
//! the two loops. The next walk then decides the test in each.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below as Below_, operand_regs, test_regs };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::blocks::{in_order, way_to, write_memory};
use crate::branches::copies::{has_room, may_grow, redirect};
use crate::motion::hoist;
use crate::ssa::roles::Roles;
use crate::unroll::copying::set_end;
use crate::unroll::peel::{Loop, Twins, code_in};
use check_reshape::Origin;
use ids::{ENTRY, Label, Run};
use machine::Width;
use mid::{BLOCKS, Cond, Func, Inst, LISTS, Operand, Otherwise, Reg, Term, Test};
use mid_func::operand::{imm, is_imm, reg, same};
use support::run;

/// What says where each register is written: the roles, and the tables of the last hoisting.
#[derive(Drop)]
pub struct Writers<'a> {
    pub roles: &'a Roles,
    pub hoisted: &'a hoist::Tables,
}

/// Whether the loop leaves the operand as it found it.
pub fn keeps(turns: &Loop, writers: &Writers, a: Operand) -> bool
    requires { Turns turns.now × Below_ REGS (operand_regs a) }
{
    let Operand::Reg { reg: r } = a else {
        return true;
    };
    let Some(home) = writers.hoisted.home_of(r) else {
        return false;
    };
    !writers.roles.is_phi(r) && in_order(&turns.analyses.graph, home) && !turns.has(home)
}

fn keeps_both(turns: &Loop, writers: &Writers, test: Test) -> bool
    requires { Turns turns.now × Below_ REGS (test_regs test) }
{
    match test {
        Test::Int { lhs, rhs, .. } => keeps(turns, writers, lhs) && keeps(turns, writers, rhs),
        Test::Float { lhs, rhs, .. } => {
            keeps(turns, writers, reg(lhs)) && keeps(turns, writers, reg(rhs))
        }
    }
}

/// How many tests leave one loop. Each costs a copy of the loop.
pub const MAX_TESTS: usize = 4;

/// The most blocks and instructions of a loop that is copied for a second test that stays in it.
const MAX_AGAIN_COST: u32 = 48;

/// A test to make before the loop. The loop itself takes one outcome, and goes on to lose further
/// tests. Its copy takes the other.
#[derive(Clone, Copy)]
struct Kept {
    test: Test,
    takes_yes: bool,
    /// The other outcome leaves the loop, so that little is left of the copy.
    leaves: bool,
}

/// The tests of one loop, those that leave it first.
#[derive(Drop)]
struct Tests {
    all: [Option<Kept>; MAX_TESTS],
}

/// Whether the outcome of one test is likely to give the other's.
fn are_alike(a: Test, b: Test) -> bool {
    match (a, b) {
        (Test::Int { lhs, rhs, .. }, Test::Int { lhs: x, rhs: y, .. }) => {
            (same(lhs, x) && same(rhs, y)) || (same(lhs, y) && same(rhs, x))
        }
        (Test::Float { lhs, rhs, .. }, Test::Float { lhs: x, rhs: y, .. }) => {
            (lhs.id == x.id && rhs.id == y.id) || (lhs.id == y.id && rhs.id == x.id)
        }
        _ => false,
    }
}

impl Tests {
    fn add(&mut self, new: Kept) {
        for k in 0..MAX_TESTS {
            match self.all[k] {
                Some(old) if are_alike(old.test, new.test) => return,
                Some(_) => {}
                None => {
                    self.all[k] = Some(new);
                    return;
                }
            }
        }
    }

    /// Where a value equals a number little is left to ask, so the loop takes the other outcome.
    fn add_staying(&mut self, test: Test) {
        let takes_yes = !matches!(test, Test::Int { cond: Cond::Eq, .. });
        self.add(Kept {
            test,
            takes_yes,
            leaves: false,
        });
    }

    /// Whether a test before the `nth` stays in the loop.
    fn one_stays_before(&self, nth: usize) -> bool {
        for k in 0..MAX_TESTS {
            if let Some(kept) = self.all[k] {
                if k < nth && !kept.leaves {
                    return true;
                }
            }
        }
        false
    }
}

/// Adds a test for each key of a short switch. With no default the last key needs none.
fn add_keys(f: &Func, on: Reg, cases: Run, otherwise: Otherwise, found: &mut Tests) {
    if cases.len as usize > MAX_TESTS || !run::within(cases, LISTS) {
        return;
    }
    for k in 0..cases.len {
        if k + 1 < cases.len || matches!(otherwise, Otherwise::Goto { .. }) {
            found.add_staying(Test::Int {
                cond: Cond::Eq,
                w: Width::W64,
                lhs: reg(on),
                rhs: imm(f.cases[(cases.first + k) as usize].key),
            });
        }
    }
}

/// Adds the tests of values that the loop keeps, by a select, a switch or a branch whose arms both
/// stay in the loop.
fn add_staying(turns: &Loop, writers: &Writers, b: Label, found: &mut Tests)
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let block = &turns.f.blocks[b.id as usize];
    for row in block.insts.first..block.insts.first + block.insts.len {
        if let Inst::Select { test, .. } = turns.f.insts[row as usize] {
            if keeps_both(turns, writers, test) {
                found.add_staying(test);
            }
        }
    }
    match block.term {
        Term::Branch { test, yes, no }
            if turns.has(yes) && turns.has(no) && keeps_both(turns, writers, test) => {
            found.add_staying(test);
            add_rung(turns.f, test, no, found);
        }
        Term::Switch {
            on,
            cases,
            otherwise,
        } if keeps(turns, writers, reg(on)) => add_keys(turns.f, on, cases, otherwise, found),
        _ => {}
    }
}

/// Adds the next test of a value that isn't the number of `test`, as a short switch leaves them.
fn add_rung(f: &Func, test: Test, rung: Label, found: &mut Tests) {
    let Test::Int {
        cond: Cond::Eq,
        lhs: key,
        ..
    } = test
    else {
        return;
    };
    let below = f.blocks[rung.id as usize % BLOCKS];
    let Term::Branch { test: next, .. } = below.term else {
        return;
    };
    if let Test::Int { lhs, rhs, .. } = next {
        if same(key, lhs) && is_imm(rhs) {
            found.add_staying(next);
        }
    }
}

/// Whether a loop inside begins in what the block dominates.
fn opens_loop(turns: &Loop, b: Label) -> bool
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let a = turns.analyses;
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let head = a.graph.order[i];
        if a.loops.is_head[head.id as usize] && a.dom.dominates(b, head) {
            return true;
        }
        i = turns.after(i);
    }
    false
}

/// Adds the test that ends the block, if it asks whether such a value reaches a number and leads to
/// a loop for long runs. Short runs then go by a copy that lacks that loop and what it crowds out.
fn add_choice(turns: &Loop, writers: &Writers, b: Label, found: &mut Tests)
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let Term::Branch { test, yes, no } = turns.f.blocks[b.id as usize].term else {
        return;
    };
    let Test::Int {
        cond: Cond::Uge,
        rhs: Operand::Imm { bits },
        ..
    } = test
    else {
        return;
    };
    if bits > 1 && turns.has(yes) && turns.has(no) && keeps_both(turns, writers, test) {
        if opens_loop(turns, yes) {
            found.add_staying(test);
        }
    }
}

/// In a longer nest one test of a turn weighs little.
const MAX_SKIPPING: u32 = 96;

/// Whether the nest is short, and only reads.
fn is_search(turns: &Loop) -> bool
    requires { Turns turns.now }
{
    let mut lines = 0u32;
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let b = turns.analyses.graph.order[i];
        let insts = turns.f.blocks[b.id as usize].insts;
        if write_memory(turns.f, insts) {
            return false;
        }
        lines = lines.saturating_add(code_in(turns.f, insts));
        i = turns.after(i);
    }
    lines <= MAX_SKIPPING
}

/// Adds the test that ends the block, if each turn asks whether such a value is 0, and one answer
/// skips the loops inside, as for an empty table. Little is left of the copy that skips them.
fn add_skip(turns: &Loop, writers: &Writers, b: Label, found: &mut Tests)
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let Term::Branch { test, yes, no } = turns.f.blocks[b.id as usize].term else {
        return;
    };
    let Test::Int {
        cond: Cond::Eq | Cond::Ne,
        rhs: Operand::Imm { bits: 0 },
        ..
    } = test
    else {
        return;
    };
    if turns.has(yes) && turns.has(no) && keeps_both(turns, writers, test) && is_passed(turns, b) {
        if opens_loop(turns, yes) != opens_loop(turns, no) && is_search(turns) {
            found.add_staying(test);
        }
    }
}

/// Adds the test that ends the block, if it is of such values and one arm leaves the loop.
fn add_leaving(turns: &Loop, writers: &Writers, b: Label, found: &mut Tests)
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    if let Term::Branch { test, yes, no } = turns.f.blocks[b.id as usize].term {
        let takes_yes = turns.has(yes);
        if takes_yes != turns.has(no) && keeps_both(turns, writers, test) {
            found.add(Kept {
                test,
                takes_yes,
                leaves: true,
            });
        }
    }
}

/// Whether each turn that comes round passes the block.
pub fn is_passed(turns: &Loop, b: Label) -> bool
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let a = turns.analyses;
    for k in 0..a.graph.npreds(turns.head) {
        let from = a.graph.pred(turns.head, k);
        if turns.has(from) && !a.dom.dominates(b, from) {
            return false;
        }
    }
    true
}

/// Whether the loop holds no other loop.
pub fn is_innermost(turns: &Loop) -> bool
    requires { Turns turns.now }
{
    let a = turns.analyses;
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let b = a.graph.order[i];
        if !a.loops.is_in(turns.head, b) {
            return false;
        }
        i = turns.after(i);
    }
    true
}

/// The tests that each turn makes or, in a loop that holds others, those that choose among them.
fn kept_tests(turns: &Loop, writers: &Writers) -> Tests
    requires { Turns turns.now }
{
    let a = turns.analyses;
    let mut found = Tests {
        all: [None; MAX_TESTS],
    };
    if !is_innermost(turns) {
        let (mut i, end) = (turns.first(), turns.end());
        while i < end {
            let b = a.graph.order[i];
            if a.loops.is_in(turns.head, b) {
                add_choice(turns, writers, b, &mut found);
                add_skip(turns, writers, b, &mut found);
            }
            i = turns.after(i);
        }
        return found;
    }
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let b = a.graph.order[i];
        if is_passed(turns, b) {
            add_leaving(turns, writers, b, &mut found);
        }
        i = turns.after(i);
    }
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let b = a.graph.order[i];
        if is_passed(turns, b) {
            add_staying(turns, writers, b, &mut found);
        }
        i = turns.after(i);
    }
    found
}

/// Turns the copy of a turn into a loop of its own.
pub fn close(turns: &Loop, out: &mut Func, twins: &Twins)
    requires { Turns turns.now × Sized out.old × EndsIn out.old }
    ensures { Grew out.old out.new }
{
    let g = &turns.analyses.graph;
    let head = turns.head;
    for k in 0..g.npreds(head) {
        let from = g.pred(head, k);
        let copy = twins.copy[from.id as usize];
        if turns.has(from) && (copy.id as usize) < out.nblocks {
            redirect(out, copy, head, twins.copy[head.id as usize]);
        }
    }
}

fn split(turns: &Loop, out: &mut Func, origins: &mut [Origin], twins: &mut Twins, kept: Kept)
    requires {
        Turns turns.now
        × (0 < turns.now.head.id)
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    turns.copy_turn(out, origins, twins);
    close(turns, out, twins);
    let stays = way_to(out, origins, turns.head);
    let other = way_to(out, origins, twins.copy[turns.head.id as usize]);
    let (yes, no) = if kept.takes_yes {
        (stays, other)
    } else {
        (other, stays)
    };
    let test = kept.test;
    let entry = turns.analyses.dom.idom[turns.head.id as usize];
    set_end(out, entry, Term::Branch { test, yes, no });
}

/// Whether the block heads a loop that one jump enters.
pub fn is_entered_by_jump(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph head.id }
    ensures { T result → 0 < head.id }
{
    if !a.loops.is_head[head.id as usize] || head.id == ENTRY.id {
        return false;
    }
    match f.blocks[a.dom.idom[head.id as usize].id as usize].term {
        Term::Jump { .. } => true,
        _ => false,
    }
}

/// Whether some loop has such a test, which may yet be too long to copy.
pub fn finds(f: &Func, analyses: &Analyses, roles: &Roles, hoisted: &hoist::Tables) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    // The copies of a larger function have no room.
    if !may_grow(f) {
        return false;
    }
    let writers = Writers { roles, hoisted };
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        if is_entered_by_jump(f, analyses, head) {
            let turns = Loop { f, analyses, head };
            if kept_tests(&turns, &writers).all[0].is_some() {
                return true;
            }
        }
    }
    false
}

/// Which test of each loop is to go, and how many blocks the function had when it was hoisted. The
/// later blocks are copies, of which the tables of the hoisting say nothing.
#[derive(Clone, Copy)]
pub struct Round {
    pub nth: usize,
    pub hoisted: usize,
}

/// Copies loops in `out`, a copy of `f`. Returns whether it copied any.
pub fn unswitch<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    writers: &Writers,
    round: Round,
    twins: &mut Twins,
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
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        let fits = has_room(out);
        if !fits || head.id as usize >= round.hoisted || !is_entered_by_jump(f, analyses, head) {
            continue;
        }
        let turns = Loop { f, analyses, head };
        if !turns.may_be_copied(twins) {
            continue;
        }
        let tests = kept_tests(&turns, writers);
        let Some(kept) = tests.all[round.nth % MAX_TESTS] else {
            continue;
        };
        if !tests.one_stays_before(round.nth) || turns.costs_at_most(twins, MAX_AGAIN_COST) {
            split(&turns, out, origins, twins, kept);
            any = true;
        }
    }
    any
}
