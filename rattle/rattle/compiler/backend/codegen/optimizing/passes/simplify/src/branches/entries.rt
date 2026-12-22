// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives a cycle with several ways in one head, as SSA form needs. A coroutine that resumes inside
//! a loop makes such a cycle. Each other way in gets a copy of the blocks from there to the head.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked, len_at };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::in_order;
use crate::branches::copies::{has_room, redirect};
use crate::edit;
use crate::unroll::peel::{Loop, Twins};
use check_reshape::Origin;
use ids::Label;
use mid::Func;
use mid_flow::graph::Graph;
use mid_func::build;
use mid_func::regs::{edge, edges};

/// The most passes over the blocks that marking takes.
const MAX_PASSES: u32 = 32;

// Until a block's copy is named, its row of `copy` holds these marks.

/// The head leads to the block, and the block to the head.
const AHEAD: u32 = 1;

const BEHIND: u32 = 2;

/// A way in leads to the block, not by the head.
const ENTERED: u32 = 4;

/// A block to which an edge goes back from a block that it does not dominate.
pub fn shared_head(_f: &Func, a: &Analyses) -> Option<Label>
    requires { Analyzed a.now _f.now }
{
    let g = &a.graph;
    for i in 0..g.norder {
        let head = g.order[i];
        for k in 0..g.npreds(head) {
            let from = g.pred(head, k);
            if in_order(g, from)
                && g.rank[from.id as usize] as usize >= i
                && !a.dom.dominates(head, from)
            {
                return Some(head);
            }
        }
    }
    None
}

/// Where the nth edge into the block comes from.
fn way_in(g: &Graph, b: Label, nth: u32) -> Label
    requires { Linked g.now × InOrder g.now b.id × (nth < len_at g.now b.id) }
    ensures { result.id < BLOCKS }
{
    g.pred(b, nth)
}

fn is_marked(twins: &Twins, b: Label, marks: u32) -> bool
    requires { b.id < BLOCKS }
{
    twins.copy[b.id as usize].id & marks == marks
}

/// Returns whether the mark is new.
fn mark(twins: &mut Twins, b: Label, marks: u32) -> bool
    requires { b.id < BLOCKS }
{
    let is_new = !is_marked(twins, b, marks);
    twins.copy[b.id as usize].id |= marks;
    is_new
}

/// Whether the block lies below the one that dominates the head.
fn is_near(turns: &Loop, b: Label) -> bool
    requires { Turns turns.now }
{
    let a = turns.analyses;
    let top = a.dom.idom[turns.head.id as usize];
    if !in_order(&a.graph, top) || !in_order(&a.graph, b) {
        return false;
    }
    top.id != b.id && a.dom.dominates(top, b)
}

/// Hands the marks on along the edges into the block. Returns whether one was new.
fn hand_on(turns: &Loop, twins: &mut Twins, b: Label, enters: bool) -> bool
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let g = &turns.analyses.graph;
    let mut any = false;
    for k in 0..g.npreds(b) {
        let from = way_in(g, b, k);
        if enters {
            let comes_in = !is_marked(twins, from, AHEAD | BEHIND)
                || is_marked(twins, from, ENTERED);
            if comes_in && b.id != turns.head.id && is_marked(twins, b, AHEAD | BEHIND) {
                any |= mark(twins, b, ENTERED);
            }
        } else if is_near(turns, from) && is_near(turns, b) {
            if is_marked(twins, from, AHEAD) {
                any |= mark(twins, b, AHEAD);
            }
            if is_marked(twins, b, BEHIND) {
                any |= mark(twins, from, BEHIND);
            }
        }
    }
    any
}

/// Passes go down the order and up in turn. Returns whether the marks came to rest.
fn spread(turns: &Loop, twins: &mut Twins, enters: bool) -> bool
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    for pass in 0..MAX_PASSES {
        let mut any = false;
        for i in 0..g.norder {
            let row = if pass % 2 == 0 { i } else { g.norder - 1 - i };
            any |= hand_on(turns, twins, g.order[row], enters);
        }
        if !any {
            return true;
        }
    }
    false
}

fn name_copies(turns: &Loop, out: &mut Func, origins: &mut [Origin], twins: &mut Twins)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let (mut i, end) = (0, turns.analyses.graph.norder);
    while i < end && has_room(out) {
        let block = turns.analyses.graph.order[i];
        if is_marked(twins, block, ENTERED) {
            let new = build::label(out);
            origins[new.id as usize] = Origin::From { block };
            twins.has[block.id as usize] = true;
            twins.copy[block.id as usize] = new;
        }
        i += 1;
    }
}

/// Copies a block. Its edges lead to the other copies.
fn copy_block(turns: &Loop, out: &mut Func, twins: &Twins, b: Label)
    requires {
        Turns turns.now × Sized out.old × EndsIn out.old × InOrder turns.now.analyses.now.graph b.id
    }
    ensures { Grew out.old out.new }
{
    let new = twins.copy[b.id as usize];
    if new.id as usize >= out.nblocks {
        return;
    }
    let block = &turns.f.blocks[b.id as usize];
    build::start(out, new);
    edit::copy_insts(turns.f, out, block.insts);
    let term = edit::copy_term(turns.f, out, block.term);
    build::end(out, new, term);
    for k in 0..edges(&block.term) {
        let to = edge(turns.f, &block.term, k);
        if twins.has[to.id as usize] {
            redirect(out, new, to, twins.copy[to.id as usize]);
        }
    }
}

/// Turns the ways into the block from outside the cycle to its copy.
fn turn_ways_in(turns: &Loop, out: &mut Func, twins: &Twins, b: Label)
    requires {
        Turns turns.now × Sized out.old × EndsIn out.old × InOrder turns.now.analyses.now.graph b.id
    }
    ensures { Grew out.old out.new }
{
    let g = &turns.analyses.graph;
    for k in 0..g.npreds(b) {
        let from = way_in(g, b, k);
        let is_inside = twins.has[from.id as usize] || is_marked(twins, from, AHEAD | BEHIND);
        if !is_inside && (from.id as usize) < out.nblocks {
            redirect(out, from, b, twins.copy[b.id as usize]);
        }
    }
}

/// Writes the copies to `out`, a copy of the function. Returns false if it gave up.
pub fn part(turns: &Loop, out: &mut Func, origins: &mut [Origin], twins: &mut Twins) -> bool
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    twins.clear(turns.f);
    mark(twins, turns.head, AHEAD | BEHIND);
    if !spread(turns, twins, false) || !spread(turns, twins, true) {
        return false;
    }
    name_copies(turns, out, origins, twins);
    let g = &turns.analyses.graph;
    for i in 0..g.norder {
        let b = g.order[i];
        if twins.has[b.id as usize] {
            copy_block(turns, out, twins, b);
            turn_ways_in(turns, out, twins, b);
        }
    }
    true
}
