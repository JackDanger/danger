// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Diamonds that only count, or pick flags.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::blocks::{only_moves, rows_of};
use crate::diamonds::costs::selects;
use crate::diamonds::worth::{arm_cost, is_cheap};
use crate::diamonds::{Diamond, chosen, diamond_at, input_of};
use crate::ssa::roles::Roles;
use crate::values::eval;
use crate::walk::threading::Copies;
use ids::{Label, Run};
use machine::Width;
use mid::{Addr, BLOCKS, Base, BinOp, Func, Inst, Operand, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::operand::{imm, reg, same, same_pair, same_test};

fn adds_one(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in 0..insts.len {
        let inst = f.insts[(insts.first + k) as usize];
        if let Inst::Bin {
            op: BinOp::Add,
            rhs: Operand::Imm { bits: 1 },
            ..
        } = inst
        {
            return true;
        }
    }
    false
}

/// The value to which the run adds 1 to make the operand.
fn stepped_from(f: &Func, insts: Run, made: Operand) -> Option<Operand>
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in 0..insts.len {
        let inst = f.insts[(insts.first + k) as usize];
        if let Inst::Bin {
            op: BinOp::Add,
            dst,
            lhs,
            rhs: Operand::Imm { bits: 1 },
            ..
        } = inst
        {
            if same(reg(dst), made) {
                return Some(lhs);
            }
        }
    }
    None
}

/// Whether the arm hands on one more than the other does. `low = middle + 1` in a search does not.
pub fn counts_past(f: &Func, arm: Run, other: Run) -> bool
    requires { Good f.now × Within_ arm f.now.ninsts × Within_ other f.now.ninsts }
{
    for k in 0..arm.len {
        let inst = f.insts[(arm.first + k) as usize];
        if let Inst::Move { dst, src } = inst {
            if let Some(from) = stepped_from(f, arm, src) {
                if same(from, input_of(f, other, dst)) {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether the test looks like that of a `bool`: of 8 or 32 bits against 0. Any other number
/// tested so is taken for a flag too.
pub fn tests_flag(test: Test) -> bool {
    match test {
        Test::Int { w, rhs, .. } => (w == Width::W8 || w == Width::W32) && same(rhs, imm(0)),
        Test::Float { .. } => false,
    }
}

/// Whether the branch looks to be on a flag, and its arms only add 1 to one value, which the walk
/// makes a sum with the test's outcome.
fn only_counts(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    tests_flag(d.test)
        && arm_cost(f, roles, d) == 1
        && selects(f, roles, d) == 1
        && (adds_one(f, d.yes.body) || adds_one(f, d.no.body))
}

/// Whether the branch looks to be on a flag, and only picks one of two values.
fn only_picks(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    tests_flag(d.test) && arm_cost(f, roles, d) == 0 && selects(f, roles, d) == 1
}

fn opposite(test: Test) -> Test {
    match test {
        Test::Int { cond, w, lhs, rhs } => Test::Int {
            cond: eval::negated(cond),
            w,
            lhs,
            rhs,
        },
        Test::Float { .. } => test,
    }
}

/// Whether the block has the outcome of the diamond's test as a flag, or the opposite of it.
fn has_flag(f: &Func, d: &Diamond) -> bool
    requires { Good f.now × (d.now.from.id < f.now.nblocks) }
{
    let own = f.blocks[d.from.id as usize].insts;
    for k in 0..own.len {
        if let Inst::Set { test, .. } = f.insts[(own.first + k) as usize] {
            if same_test(test, d.test) || same_test(opposite(test), d.test) {
                return true;
            }
        }
    }
    false
}

/// Whether one run hands on 1 where the other hands on 0.
pub fn hand_on_flag(f: &Func, yes: Run, no: Run) -> bool
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
{
    for k in 0..yes.len {
        if let Inst::Move { dst, src } = f.insts[(yes.first + k) as usize] {
            if same_pair(src, input_of(f, no, dst), imm(1), imm(0)) {
                return true;
            }
        }
    }
    false
}

/// Whether the rows store, or with `loads` load, at the address that they read from the phi register.
fn use_place(f: &Func, rows: Run, phi: Reg, loads: bool) -> bool
    requires { Good f.now × Within_ rows f.now.ninsts }
{
    let mut place = phi;
    for k in 0..rows.len {
        let inst = f.insts[(rows.first + k) as usize];
        match inst {
            Inst::Move { dst, src } if same(src, reg(phi)) => place = dst,
            Inst::Store {
                addr: Addr {
                    base: Base::Reg { reg: base },
                    ..
                },
                ..
            } if base.id == place.id => return true,
            Inst::Load {
                addr: Addr {
                    base: Base::Reg { reg: base },
                    ..
                },
                ..
            } if loads && base.id == place.id => return true,
            _ => {}
        }
    }
    false
}

/// Whether the arm hands on a place that the block where it ends uses so.
pub fn hands_on_place(f: &Func, arm: Label, loads: bool) -> bool
    requires { Good f.now }
{
    let Term::Jump { to } = f.blocks[arm.id as usize % BLOCKS].term else {
        return false;
    };
    let (own, below) = (rows_of(f, arm), rows_of(f, to));
    for k in 0..own.len {
        if let Inst::Move { dst, .. } = f.insts[(own.first + k) as usize] {
            if use_place(f, below, dst, loads) {
                return true;
            }
        }
    }
    false
}

fn picks_place(f: &Func, d: &Diamond, loads: bool) -> bool
    requires { Good f.now }
{
    match f.blocks[d.from.id as usize % BLOCKS].term {
        Term::Branch { yes, .. } => hands_on_place(f, yes, loads),
        _ => false,
    }
}

/// Whether the branch picks a value by a test whose outcome is also wanted as a flag, as a
/// partition picks a place and counts.
pub fn picks_by_flag(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let picks = selects(f, roles, d);
    (picks == 1 && arm_cost(f, roles, d) == 0 && has_flag(f, d))
        || (picks == 2 && hand_on_flag(f, d.yes.inputs, d.no.inputs) && picks_place(f, d, false))
        || (only_picks(f, roles, d) && picks_place(f, d, true))
}

/// Whether the operand looks to be 0 or 1: such a number, what the branch tests as it would a flag,
/// or the outcome of a test in the branch's block.
pub fn is_flag(f: &Func, d: &Diamond, a: Operand) -> bool
    requires { Good f.now × (d.now.from.id < f.now.nblocks) }
{
    if same(a, imm(0)) || same(a, imm(1)) {
        return true;
    }
    if let Test::Int { lhs, .. } = d.test {
        if tests_flag(d.test) && same(lhs, a) {
            return true;
        }
    }
    let own = f.blocks[d.from.id as usize].insts;
    for k in 0..own.len {
        if let Inst::Set { dst, .. } = f.insts[(own.first + k) as usize] {
            if same(a, reg(dst)) {
                return true;
            }
        }
    }
    false
}

/// Whether each select has a flag on one side, as one link of `&&` or `||` has.
fn picks_flags(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if !is_flag(f, d, yes) && !is_flag(f, d, no) {
                return false;
            }
        }
    }
    true
}

/// How many jumps and links of a condition may lie before the count.
const MAX_LINKS: u32 = 8;

/// Whether the diamond counts, or is a link of a condition under which later code only counts.
pub fn ends_in_count(f: &Func, g: &Graph, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    only_counts(f, roles, d) || (picks_flags(f, roles, d) && leads_to_count(f, g, roles, d.merge))
}

fn leads_to_count(f: &Func, g: &Graph, roles: &Roles, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let mut at = b;
    for counter in 0..MAX_LINKS {
        if let Term::Jump { to } = f.blocks[at.id as usize].term {
            at = to;
            continue;
        }
        let Some(d) = diamond_at(f, g, at) else {
            return false;
        };
        if !is_cheap(f, roles, &d) {
            return false;
        }
        if only_counts(f, roles, &d) || only_picks(f, roles, &d) || picks_by_flag(f, roles, &d) {
            return true;
        }
        if !picks_flags(f, roles, &d) {
            return false;
        }
        at = d.merge;
    }
    false
}

/// How many blocks of moves may stand before a branch that picks by a flag.
const MAX_MOVES: u32 = 4;

fn jumps_to(f: &Func, b: Label) -> Option<Label> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    match term {
        Term::Jump { to } => Some(to),
        _ => None,
    }
}

/// Whether the blocks from `b` on only move values and jump, up to a branch that picks by a flag.
fn comes_to_pick(f: &Func, g: &Graph, roles: &Roles, b: Label) -> bool
    requires { Good f.now × Linked g.now }
{
    let mut at = b;
    for counter in 0..MAX_MOVES {
        if at.id as usize >= f.nblocks {
            return false;
        }
        if let Some(d) = diamond_at(f, g, at) {
            if is_cheap(f, roles, &d) && picks_by_flag(f, roles, &d) {
                return true;
            }
        }
        if !only_moves(f, rows_of(f, at)) {
            return false;
        }
        let Some(next) = jumps_to(f, at) else {
            return false;
        };
        at = next;
    }
    false
}

/// Drops the copies that would take such a branch apart again once it is flattened.
pub fn spare_picks(f: &Func, g: &Graph, roles: &Roles, copies: &mut Copies)
    requires { Good f.now × Linked g.now }
    ensures { OnlyListed copies.old copies.new }
{
    for k in 0..copies.take_all() {
        let edge = copies.list[k];
        if !comes_to_pick(f, g, roles, edge.to) {
            copies.keep(edge);
        }
    }
}
