// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for a short loop round a loop whose start or end it counts, as in an insertion sort
//! of a few items. Once the outer loop is unrolled, the turns of each inner one are known.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks };

use crate::analyses::Analyses;
use crate::ssa::roles::{Role, Roles};
use crate::unroll::count::{counted_at, trip_count};
use crate::unroll::counted::Tables;
use crate::unroll::measure::{capped, def, measure_block};
use ids::{Label, Run};
use mid::{BLOCKS, Func, INSTS, Inst, Operand, REGS, Reg, Term, Test};
use mid_func::operand::{is_imm, reg, same};

/// The most turns of the outer loop.
const MAX_TURNS: u32 = 8;

/// How many operations with a number may lie between the counter and the inner loop's bound.
const MAX_DEPTH: u32 = 3;

/// Whether the operand is the counter, or comes from it and numbers alone.
fn comes_from(f: &Func, t: &Tables, a: Operand, counter: Reg) -> bool
    requires { Good f.now }
{
    let mut at = a;
    for nth_turn in 0..MAX_DEPTH {
        if same(at, reg(counter)) {
            return true;
        }
        let Operand::Reg { reg: made } = at else {
            return false;
        };
        at = match def(f, t, made) {
            Inst::Bin { lhs, rhs, .. } if is_imm(rhs) => lhs,
            Inst::Bin { lhs, rhs, .. } if is_imm(lhs) => rhs,
            Inst::Zext { src, .. } | Inst::AssumeFits { src, .. } => reg(src),
            _ => return false,
        };
    }
    same(at, reg(counter))
}

fn tests(f: &Func, t: &Tables, b: Label, counter: Reg) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let row = f.blocks[b.id as usize];
    let term = row.term;
    let Term::Branch {
        test: Test::Int { lhs, rhs, .. },
        ..
    } = term
    else {
        return false;
    };
    comes_from(f, t, lhs, counter) || comes_from(f, t, rhs, counter)
}

/// Whether the block starts a value of another loop than that of `head` from the counter.
fn starts(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    b: Label,
    head: Label,
    counter: Reg,
) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    for k in 0..insts.len {
        let Inst::Move { dst, src } = f.insts[(insts.first as usize + k as usize) % INSTS] else {
            continue;
        };
        let Role::Phi { block, .. } = roles.of[dst.id as usize % REGS] else {
            continue;
        };
        let is_inner = a.loops.is_head[block.id as usize % BLOCKS] && block.id != head.id;
        if is_inner && comes_from(f, t, src, counter) {
            return true;
        }
    }
    false
}

fn bounds_inner(f: &Func, a: &Analyses, roles: &Roles, t: &Tables, blocks: Run, phi: Reg) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let Role::Phi {
        block: head,
        result,
        ..
    } = roles.of[phi.id as usize % REGS]
    else {
        return false;
    };
    for k in 0..blocks.len {
        let b = t.members[(blocks.first + k) as usize];
        let found = if a.loops.is_in(head, b) {
            starts(f, a, roles, t, b, head, result)
        } else {
            tests(f, t, b, result)
        };
        if found {
            return true;
        }
    }
    false
}

/// What one turn costs, where no listed block lies deeper than the inner loop.
fn cost_of_turn(f: &Func, a: &Analyses, t: &Tables, blocks: Run) -> Option<u32>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let head = t.members[blocks.first as usize];
    let deepest = a.loops.depth[head.id as usize % BLOCKS] as u32 + 1;
    let mut cost = 0;
    for k in 0..blocks.len {
        let b = t.members[(blocks.first + k) as usize];
        if a.loops.depth[b.id as usize % BLOCKS] as u32 > deepest {
            return None;
        }
        cost = capped(cost, measure_block(f, a, head, b).cost);
    }
    Some(cost)
}

/// How many turns the listed loop takes, if it is such a loop and all of them cost at most `most`.
pub fn turns(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    entry: Label,
    blocks: Run,
    most: u32,
) -> Option<u32>
    requires { Good f.now × Blocks f.now t.now blocks × (entry.id < f.now.nblocks) }
{
    let cost = cost_of_turn(f, a, t, blocks)?;
    let head = t.members[blocks.first as usize];
    for k in 0..blocks.len {
        let b = t.members[(blocks.first + k) as usize];
        if !a.loops.is_in(head, b) {
            continue;
        }
        let Some(count) = counted_at(f, a, roles, t, blocks, b) else {
            continue;
        };
        let n = trip_count(f, t, entry, count);
        if n <= MAX_TURNS
            && n.saturating_mul(cost) <= most
            && bounds_inner(f, a, roles, t, blocks, count.phi)
        {
            return Some(n);
        }
    }
    None
}
