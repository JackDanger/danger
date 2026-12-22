// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A running choice between floats, as `best = best.min(x)`, in a loop that holds another loop. The
//! outer loop often takes few turns, so its branch is missed, and the inner loop hides the wait for
//! a select. And a running choice between values of several words, which is better left a branch.

ghost { from Rattle.mid.specs.Shape use Within as Inside };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::diamonds::costs::selects;
use crate::diamonds::rests::is_carried;
use crate::diamonds::shared::{MAX_SCANNED, after_head};
use crate::diamonds::{Diamond, input_of};
use crate::ssa::roles::{Role, Roles};
use ids::{Label, Run};
use mid::{BLOCKS, Func, INSTS, Inst, Operand, REGS, Reg, Test};
use mid_flow::graph::Graph;
use mid_flow::loops::{Loops, Within};
use mid_func::operand::{is_imm, reg, same};

/// The lines that do more than move.
fn working(f: &Func, insts: Run) -> u32 {
    let mut count = 0u32;
    for k in 0..insts.len {
        let line = &f.insts[(insts.first as usize + k as usize) % INSTS];
        count = count.saturating_add(!matches!(*line, Inst::Nop | Inst::Move { .. }) as u32);
    }
    count
}

/// How many of a block's last lines are read for the flags of its test.
const MAX_BACK: u32 = 12;

/// Whether the test is of floats, or follows two flags of such tests, as in `min` and `max`.
fn tests_floats(f: &Func, d: &Diamond) -> bool {
    if let Test::Float { .. } = d.test {
        return true;
    }
    let insts = f.blocks[d.from.id as usize % BLOCKS].insts;
    let mut flags = 0u32;
    for k in insts.len.saturating_sub(MAX_BACK)..insts.len {
        let line = f.insts[(insts.first as usize + k as usize) % INSTS];
        if let Inst::Set {
            test: Test::Float { .. },
            ..
        } = line
        {
            flags = flags.saturating_add(1);
        }
    }
    flags >= 2
}

/// Whether the loop carries `kept`, and hands what the phi register takes to its next turn.
fn goes_round(
    f: &Func,
    g: &Graph,
    nest: &Loops,
    roles: &Roles,
    d: &Diamond,
    phi: Reg,
    kept: Operand,
) -> bool
    requires { Good f.now × (d.now.from.id < f.now.nblocks) }
{
    let Role::Phi { result, .. } = roles.of[phi.id as usize % REGS] else {
        return false;
    };
    is_carried(f, g, nest, roles, d.from, kept, phi)
        || is_carried(f, g, nest, roles, d.from, kept, result)
}

fn is_of_join(roles: &Roles, d: &Diamond, phi: Reg) -> bool {
    match roles.of[phi.id as usize % REGS] {
        Role::Phi { block, .. } => block.id == d.merge.id,
        Role::Value => false,
    }
}

/// Whether each value that the arms pick is kept for the next turn by one of them.
fn keeps_or_replaces(f: &Func, g: &Graph, nest: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires {
        Good f.now
        × (d.now.from.id < f.now.nblocks)
        × Inside d.now.yes.inputs f.now.ninsts
        × Inside d.now.no.inputs f.now.ninsts
    }
{
    let insts = d.yes.inputs;
    for k in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, src } = f.insts[k as usize] {
            let other = input_of(f, d.no.inputs, dst);
            if is_of_join(roles, d, dst)
                && !same(src, other)
                && !goes_round(f, g, nest, roles, d, dst, src)
                && !goes_round(f, g, nest, roles, d, dst, other)
            {
                return false;
            }
        }
    }
    true
}

fn is_just_inside(nest: &Loops, head: Label, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    let Within::Loop { head: inner } = nest.innermost(b) else {
        return false;
    };
    match nest.parent_loop[inner.id as usize % BLOCKS] {
        Within::Loop { head: outer } => outer.id == head.id,
        Within::None => false,
    }
}

/// With fewer lines and blocks, an inner loop may only skip items, as in `skip`.
const MIN_INNER: u32 = 12;

fn holds_work(f: &Func, g: &Graph, nest: &Loops, head: Label) -> bool
    requires { Good f.now }
{
    let mut lines = 0u32;
    for k in 0..MAX_SCANNED {
        let Some(block) = after_head(f, g, head, k) else {
            break;
        };
        if is_just_inside(nest, head, block) {
            lines = lines
                .saturating_add(working(f, f.blocks[block.id as usize].insts))
                .saturating_add(1);
            if lines >= MIN_INNER {
                return true;
            }
        }
    }
    false
}

pub fn is_hidden(f: &Func, g: &Graph, nest: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((h : Graph) × Shaped f.now h d.now) }
{
    let Within::Loop { head } = nest.innermost(d.from) else {
        return false;
    };
    tests_floats(f, d)
        && working(f, d.yes.body) == 0
        && working(f, d.no.body) == 0
        && holds_work(f, g, nest, head)
        && keeps_or_replaces(f, g, nest, roles, d)
}

/// Whether the test reads a flag that a select of the block picks, as an order of two keys does.
fn tests_picked_flag(f: &Func, d: &Diamond) -> bool {
    let Test::Int { lhs, rhs, .. } = d.test else {
        return false;
    };
    let insts = f.blocks[d.from.id as usize % BLOCKS].insts;
    for k in insts.len.saturating_sub(MAX_BACK)..insts.len {
        let line = f.insts[(insts.first as usize + k as usize) % INSTS];
        if let Inst::Select { dst, .. } = line {
            if same(lhs, reg(dst)) {
                return is_imm(rhs);
            }
        }
    }
    false
}

/// Whether each turn would wait for the flag, its test and the selects of the turn before. The
/// branch seldom replaces what it keeps.
pub fn is_long(f: &Func, g: &Graph, nest: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((h : Graph) × Shaped f.now h d.now) }
{
    selects(f, roles, d) >= 2
        && tests_picked_flag(f, d)
        && working(f, d.yes.body) == 0
        && working(f, d.no.body) == 0
        && keeps_or_replaces(f, g, nest, roles, d)
}
