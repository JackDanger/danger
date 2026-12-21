// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for two loops that are one, as `count` over `filter`. The outer head only moves
//! values, so a copy of it on the way round leads straight to the inner head. That pays where the
//! outer does little, since the branch can be flattened, and where the turns are few, since they
//! can be unrolled.

ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Nest use Nest };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use InOrderIf, OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::blocks::{input_from, only_moves};
use crate::diamonds::Threaded;
use crate::diamonds::checked::check_of;
use crate::diamonds::costs::cost;
use crate::ssa::roles::Roles;
use crate::walk::threading::{Copied, Copies};
use ids::Label;
use mid::{BLOCKS, Func, Operand, Reg, Term, Test};
use support::word;

/// The most that the outer loop may do besides.
const MAX_COST: u32 = 16;

/// The head of the loop to which this head hands its values on.
fn inner_head(f: &Func, a: &Analyses, outer: Label) -> Option<Label>
    requires { Good f.now }
{
    if outer.id as usize >= f.nblocks {
        return None;
    }
    let block = &f.blocks[outer.id as usize];
    let Term::Jump { to } = block.term else {
        return None;
    };
    let is_nest = a.loops.is_head[outer.id as usize] && a.loops.is_head[to.id as usize];
    if is_nest && to.id != outer.id && only_moves(f, block.insts) {
        Some(to)
    } else {
        None
    }
}

/// The one block that closes the loop, where one other edge enters it.
fn latch(a: &Analyses, head: Label) -> Option<Label>
    requires { Linked a.now.graph × Nest a.now.loops a.now.graph × InOrder a.now.graph head.id }
    ensures { InOrderIf a.now.graph result }
{
    if a.graph.npreds(head) != 2 {
        return None;
    }
    let first = a.graph.pred(head, 0);
    if a.loops.contains(&a.graph, head, first) {
        Some(first)
    } else {
        Some(a.graph.pred(head, 1))
    }
}

/// Whether the block is a cheap arm of a branch in the inner loop.
fn is_arm_of(f: &Func, a: &Analyses, roles: &Roles, arm: Label, inner: Label) -> bool
    requires {
        Good f.now × Linked a.now.graph × Nest a.now.loops a.now.graph × InOrder a.now.graph arm.id
    }
{
    if arm.id as usize >= f.nblocks {
        return false;
    }
    let block = &f.blocks[arm.id as usize];
    if !matches!(block.term, Term::Jump { .. }) && check_of(f, arm).is_none() {
        return false;
    }
    if a.graph.npreds(arm) != 1 || cost(f, roles, block.insts) > MAX_COST {
        return false;
    }
    let from = a.graph.pred(arm, 0);
    let Term::Branch { .. } = f.blocks[from.id as usize].term else {
        return false;
    };
    a.loops.contains(&a.graph, inner, from)
}

/// Whether the block is the cheap rest of such an arm, after a check.
fn follows_check(f: &Func, a: &Analyses, roles: &Roles, rest: Label, inner: Label) -> bool
    requires {
        Good f.now × Linked a.now.graph × Nest a.now.loops a.now.graph × InOrder a.now.graph rest.id
    }
{
    if rest.id as usize >= f.nblocks || a.graph.npreds(rest) != 1 {
        return false;
    }
    let block = &f.blocks[rest.id as usize];
    let arm = a.graph.pred(rest, 0);
    matches!(block.term, Term::Jump { .. })
        && cost(f, roles, block.insts) <= MAX_COST
        && check_of(f, arm).is_some()
        && is_arm_of(f, a, roles, arm, inner)
}

/// The latch of the outer loop, if it is a cheap arm of a branch in the inner loop.
fn way_round(f: &Func, a: &Analyses, roles: &Roles, outer: Label, inner: Label) -> Option<Label>
    requires {
        Good f.now
        × Linked a.now.graph
        × Nest a.now.loops a.now.graph
        × InOrder a.now.graph outer.id
    }
{
    let arm = latch(a, outer)?;
    if is_arm_of(f, a, roles, arm, inner) || follows_check(f, a, roles, arm, inner) {
        Some(arm)
    } else {
        None
    }
}

/// The most heads in a row that hand their values on.
const MAX_HEADS: u32 = 4;

/// The number that the head's `read` holds where a run first comes to it. One that is set below
/// `outer` is set anew on each way round it, and does not count.
fn start_of(f: &Func, a: &Analyses, head: Label, read: Reg, outer: Label) -> Option<u64>
    requires { Good f.now }
{
    let (mut head, mut read, mut is_below) = (head, read, true);
    for counter in 0..2 * MAX_HEADS {
        let at = head.id as usize % BLOCKS;
        let above = a.dom.idom[at];
        if !a.loops.is_head[at] || head.id as usize >= f.nblocks || above.id as usize >= f.nblocks {
            return None;
        }
        let Operand::Reg { reg: phi } = input_from(f, head, read)? else {
            return None;
        };
        is_below &= head.id != outer.id;
        match input_from(f, above, phi)? {
            Operand::Imm { .. } if is_below => return None,
            Operand::Imm { bits } => return Some(bits),
            Operand::Reg { reg } => read = reg,
        }
        head = above;
    }
    None
}

/// How far from its bound a counter may start, at least and at most.
const MIN_TURNS: u64 = 2;

const MAX_TURNS: u64 = 16;

fn is_near(start: u64, bound: u64) -> bool {
    let apart = word::sub(start, bound).min(word::sub(bound, start));
    MIN_TURNS <= apart && apart <= MAX_TURNS
}

/// Whether the innermost of the heads tests a value that starts near its bound, as over an array.
fn counts_few(f: &Func, a: &Analyses, outer: Label) -> bool
    requires { Good f.now }
{
    let mut head = outer;
    for counter in 0..MAX_HEADS {
        head = inner_head(f, a, head).unwrap_or(head);
    }
    let block = f.blocks[head.id as usize % BLOCKS];
    let term = block.term;
    let Term::Branch {
        test: Test::Int {
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits },
            ..
        },
        ..
    } = term
    else {
        return false;
    };
    match start_of(f, a, head, reg, outer) {
        Some(start) => is_near(start, bits),
        None => false,
    }
}

fn propose(copies: &mut Copies, ends: &mut Threaded, from: Label, to: Label)
    ensures { OnlyListed copies.old copies.new }
{
    if !ends.touches(from) {
        let blocks = 1;
        ends.add(copies, Copied { from, to, blocks });
    }
}

/// Gives each way round the loop a copy of its head.
fn propose_each(a: &Analyses, copies: &mut Copies, ends: &mut Threaded, outer: Label)
    requires { Linked a.now.graph × Nest a.now.loops a.now.graph × InOrder a.now.graph outer.id }
    ensures { OnlyListed copies.old copies.new }
{
    for k in 0..a.graph.npreds(outer) {
        let from = a.graph.pred(outer, k);
        if a.loops.contains(&a.graph, outer, from) {
            propose(copies, ends, from, outer);
        }
    }
}

/// Adds the copies to those that threading proposes, whose `ends` are marked.
pub fn join(f: &Func, a: &Analyses, roles: &Roles, copies: &mut Copies, ends: &mut Threaded)
    requires { Good f.now × Linked a.now.graph × Nest a.now.loops a.now.graph }
    ensures { OnlyListed copies.old copies.new }
{
    for i in 1..a.graph.norder {
        let outer = a.graph.order[i];
        let Some(inner) = inner_head(f, a, outer) else {
            continue;
        };
        if counts_few(f, a, outer) {
            propose_each(a, copies, ends, outer);
        } else if let Some(arm) = way_round(f, a, roles, outer, inner) {
            propose(copies, ends, arm, outer);
        }
    }
}
