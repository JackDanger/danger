// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branches whose two ways come to one block.

ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{in_order, is_empty, past_bare};
use crate::diamonds::bounds::takes_bit;
use crate::walk::threading::{Copied, Copies};
use ids::Label;
use mid::{BLOCKS, Func, Term, Test};
use mid_func::operand::same_pair;

/// Whether the two ways of the block's branch come to one block. The branch is about to go, and a
/// copy onto a way would keep it.
pub fn ends_idle(f: &Func, b: Label) -> bool
    requires { Good f.now }
{
    let term = f.blocks[b.id as usize % BLOCKS].term;
    match term {
        Term::Branch { yes, no, .. } => past_bare(f, yes).id == past_bare(f, no).id,
        _ => false,
    }
}

/// Whether `second` only tests again what `first` tests, and each has a way to `to`. The two tests
/// are about to be one.
fn meet_at(f: &Func, first: Label, second: Label, other: Label, to: Label) -> bool
    requires { Good f.now }
{
    let above = f.blocks[first.id as usize % BLOCKS].term;
    let below = f.blocks[second.id as usize % BLOCKS].term;
    let (
        Term::Branch { test, .. },
        Term::Branch {
            test: again,
            yes,
            no,
        },
    ) = (above, below)
    else {
        return false;
    };
    let (Test::Int { lhs, rhs, .. }, Test::Int { lhs: x, rhs: y, .. }) = (test, again) else {
        return false;
    };
    same_pair(lhs, rhs, x, y)
        && is_empty(f, second)
        && past_bare(f, other).id == to.id
        && (past_bare(f, yes).id == to.id || past_bare(f, no).id == to.id)
}

/// Whether the block's branch is the first of two such tests.
fn starts_pair(f: &Func, b: Label, to: Label) -> bool
    requires { Good f.now }
{
    let term = f.blocks[b.id as usize % BLOCKS].term;
    match term {
        Term::Branch { yes, no, .. } => meet_at(f, b, yes, no, to) || meet_at(f, b, no, yes, to),
        _ => false,
    }
}

/// Whether the edge is a way of one of two such tests.
fn leaves_pair(f: &Func, a: &Analyses, edge: Copied) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    if !in_order(&a.graph, edge.from) {
        return false;
    }
    let mut at = edge.from;
    if past_bare(f, at).id != at.id {
        at = a.dom.idom[at.id as usize % BLOCKS];
    }
    let above = a.dom.idom[at.id as usize % BLOCKS];
    starts_pair(f, at, edge.to) || (is_empty(f, at) && starts_pair(f, above, edge.to))
}

/// Drops the copies below such branches.
pub fn spare_idle(f: &Func, a: &Analyses, copies: &mut Copies)
    requires { Good f.now × Analyzed a.now f.now }
    ensures { OnlyListed copies.old copies.new }
{
    for k in 0..copies.take_all() {
        let edge = copies.list[k];
        if !ends_idle(f, edge.from) && !leaves_pair(f, a, edge) && !takes_bit(f, a, edge) {
            copies.keep(edge);
        }
    }
}
