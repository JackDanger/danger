// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search: a comparison that answers less, equal or greater by its tests, and blocks whose ways
//! only pick values until they meet.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.TheConstants use walk-deciding-lookup-region-ROOM as ROOM };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.Walk.Pending use WaysIn, most, work };

use crate::analyses::Analyses;
use crate::blocks::only_moves;
use crate::walk::deciding::ways::is_equality;
use ids::Label;
use mid::{Func, Term, Test};
use mid_func::operand::{is_imm, reg, same_pair};
use mid_func::regs::{edge, edges};
use shallow::FixedStack;

/// The most blocks on a way.
pub const MAX_DEPTH: u32 = 16;

const MAX_EDGES: u32 = 3;

/// Whether both tests read the same operands: two floats, or two words of which both tests ask
/// order, or one asks equality and the other order.
fn are_paired(test: Test, again: Test) -> bool {
    match (test, again) {
        (
            Test::Int { cond, w, lhs, rhs },
            Test::Int {
                cond: other,
                w: width,
                lhs: x,
                rhs: y,
            },
        ) => {
            let orders = !is_equality(cond) && !is_equality(other);
            (orders || (is_equality(cond) != is_equality(other) && !is_imm(rhs)))
                && w == width
                && same_pair(lhs, rhs, x, y)
        }
        (Test::Float { lhs, rhs, .. }, Test::Float { lhs: x, rhs: y, .. }) => {
            same_pair(reg(lhs), reg(rhs), reg(x), reg(y))
        }
        _ => false,
    }
}

/// Whether `second` only compares the operands of `test` again.
fn compares_again(f: &Func, a: &Analyses, test: Test, second: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (second.id < f.now.nblocks) }
{
    let block = &f.blocks[second.id as usize];
    let Term::Branch { test: again, .. } = block.term else {
        return false;
    };
    a.graph.npreds(second) == 1 && are_paired(test, again) && only_moves(f, block.insts)
}

pub fn compares(f: &Func, a: &Analyses, b: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (b.id < f.now.nblocks) }
{
    let Term::Branch { test, yes, no } = f.blocks[b.id as usize].term else {
        return false;
    };
    compares_again(f, a, test, yes) || compares_again(f, a, test, no)
}

/// Where the first way from `b` meets another way from it, or comes to `outer`. Else `b`.
pub fn first_meeting(f: &Func, a: &Analyses, b: Label, outer: Label) -> Label
    requires { Good f.now × Analyzed a.now f.now × (b.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    let mut at = b;
    for counter in 0..MAX_DEPTH {
        let term = &f.blocks[at.id as usize].term;
        if edges(term) == 0 {
            return b;
        }
        at = edge(f, term, 0);
        if a.loops.is_head[at.id as usize] {
            return b;
        }
        if at.id == outer.id || (a.graph.npreds(at) > 1 && a.dom.idom[at.id as usize].id == b.id) {
            return at;
        }
    }
    b
}

/// The ways from `at` to `merge`, which may each pass `depth` blocks.
#[derive(Clone, Copy)]
struct Ways {
    at: Label,
    merge: Label,
    depth: u32,
}

/// The first block adds at most `MAX_EDGES` ways, and so does each level below it.
const ROOM: usize = MAX_EDGES as usize * (MAX_DEPTH as usize + 1);

/// Adds the ways from each arm of `from.at`. False if the arms are too few or too many, or if one
/// has another way in.
fn add_arms(f: &Func, a: &Analyses, pending: &mut FixedStack<Ways, ROOM>, from: Ways) -> bool
    requires {
        Good f.now
        × Analyzed a.now f.now
        × (from.at.id < f.now.nblocks)
        × WaysIn f.now pending.old
        × (length pending.old + 3 * from.depth + 3 ≤ ROOM)
    }
    ensures {
        WaysIn f.now pending.new × (work pending.new ≤ work pending.old + 3 * most from.depth)
    }
{
    let term = &f.blocks[from.at.id as usize].term;
    if edges(term) < 2 || MAX_EDGES < edges(term) {
        return false;
    }
    for k in 0..edges(term) {
        let at = edge(f, term, k);
        if a.graph.npreds(at) != 1 {
            return false;
        }
        pending.push(Ways { at, ..from });
    }
    true
}

/// Whether each way from the end of `b` comes to `merge` through blocks that only move.
fn arms_pick(f: &Func, a: &Analyses, b: Label, merge: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (b.id < f.now.nblocks) }
{
    let mut pending = FixedStack::new();
    let all = Ways {
        at: b,
        merge,
        depth: MAX_DEPTH,
    };
    if !add_arms(f, a, &mut pending, all) {
        return false;
    }
    while let Some(Ways { at, merge, depth }) = pending.pop() {
        let block = &f.blocks[at.id as usize];
        if depth == 0 || at.id == merge.id || !only_moves(f, block.insts) {
            return false;
        }
        let depth = depth - 1;
        let on = Ways { at, merge, depth };
        match block.term {
            Term::Jump { to } if to.id == merge.id => {}
            Term::Jump { to } if a.graph.npreds(to) == 1 => pending.push(Ways { at: to, ..on }),
            Term::Branch { .. } | Term::Switch { .. } => {
                let inner = first_meeting(f, a, at, merge);
                if inner.id == at.id {
                    return false;
                }
                if inner.id != merge.id {
                    pending.push(Ways { at: inner, ..on });
                }
                if !add_arms(f, a, &mut pending, Ways { merge: inner, ..on }) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Where the ways from the end of `b` meet, if they only pick values. Else `b`.
pub fn meeting(f: &Func, a: &Analyses, b: Label) -> Label
    requires { Good f.now × Analyzed a.now f.now × (b.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    let merge = first_meeting(f, a, b, b);
    if merge.id != b.id && arms_pick(f, a, b, merge) {
        merge
    } else {
        b
    }
}
