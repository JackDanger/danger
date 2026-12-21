// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for loops that write no memory. The walk keeps what it knows of memory through such a
//! loop, and gives up where a way back shows another memory.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use ClaimsOnly };

use crate::analyses::Analyses;
use crate::blocks::write_memory;
use crate::walk::tables::edges::is_over;
use ids::{ENTRY, Label};
use mid::{BLOCKS, Func};
use mid_flow::graph::EDGES;
use mid_flow::loops::Within;
use support::run;

/// Whether an edge into the block comes from a block that the walk reaches later, and is no way
/// back to the block as a head. The walk then gives the block a new memory, and the loop is no use.
fn has_later_way_in(a: &Analyses, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    let row = b.id as usize;
    let preds = a.graph.preds[row];
    if !run::within(preds, EDGES) {
        return true;
    }
    for k in preds.first..preds.first + preds.len {
        let from = a.graph.sources[k as usize].id as usize % BLOCKS;
        let is_back = a.loops.is_head[row] && is_over(a, b, Label { id: from as u32 });
        if a.graph.rank[from] >= a.graph.rank[row] && !is_back {
            return true;
        }
    }
    false
}

/// Whether the innermost loop round the block is claimed.
fn is_claimed(a: &Analyses, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    match a.loops.innermost(b) {
        Within::Loop { head } => a.still[head.id as usize % BLOCKS],
        Within::None => false,
    }
}

/// Takes the claim from the loops round the block, up to the first that has lost it.
fn disturb(a: &mut Analyses, b: Label)
    requires { b.id < BLOCKS }
    ensures { ClaimsOnly a.old a.new }
{
    let mut within = a.loops.innermost(b);
    for counter in 0..BLOCKS {
        let Within::Loop { head } = within else {
            return;
        };
        let row = head.id as usize % BLOCKS;
        if !a.still[row] {
            return;
        }
        a.still[row] = false;
        within = a.loops.parent_loop[row];
    }
}

/// Claims each such loop if `is_wanted`, and else none.
pub fn claim(f: &Func, a: &mut Analyses, is_wanted: bool)
    requires { Good f.now }
    ensures { ClaimsOnly a.old a.new }
{
    for b in 0..f.nblocks {
        a.still[b] = is_wanted && a.loops.is_head[b] && b != ENTRY.id as usize;
    }
    for i in 0..a.graph.norder {
        let b = a.graph.order[i % BLOCKS].id as usize % BLOCKS;
        let block = Label { id: b as u32 };
        if is_claimed(a, block)
            && (write_memory(f, f.blocks[b].insts) || has_later_way_in(a, block))
        {
            disturb(a, block);
        }
    }
}
