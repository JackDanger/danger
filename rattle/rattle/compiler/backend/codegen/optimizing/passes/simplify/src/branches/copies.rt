// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Steps that add blocks on edges: jump threading, loop rotation, preheaders, exits and blocks for
//! moved loads. Each adds to a copy of the function, and records new blocks' origins for
//! `check_reshape`.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Flow use Linked, len_at };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use CopyIn, CopyOk, Grew, PlansFit };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.vector.specs.Chains use ChainReady };

use crate::analyses::Analyses;
use crate::blocks::{in_order, way_to};
use crate::diamonds::idle::ends_idle;
use crate::diamonds::maps::Maps;
use crate::edit;
use crate::motion::carried;
use crate::motion::carried::{Carrying, Plans};
use crate::walk::tables::edges::goes_to;
use crate::walk::threading::{COPIES, Copied, Copies};
use check_reshape::Origin;
use ids::{ENTRY, Label, Run};
use mid::{BLOCKS, Func, Inst, LISTS, MAX_GROWN_INSTS, Operand, Otherwise, Term, Test};
use mid_flow::graph::Graph;
use mid_func::build;
use vector::chain::Chain;

fn replace(edge: &mut Label, old: Label, new: Label) {
    if edge.id == old.id {
        *edge = new;
    }
}

/// Redirects the edges from `from` to `old` to `new`.
pub fn redirect(f: &mut Func, from: Label, old: Label, new: Label)
    requires { Sized f.old × EndsIn f.old × (from.id < f.old.nblocks) }
    ensures { Grew f.old f.new }
{
    match &mut f.blocks[from.id as usize].term {
        Term::Return { .. } | Term::Stuck => {}
        Term::Jump { to } => replace(to, old, new),
        Term::Branch { yes, no, .. } => {
            replace(yes, old, new);
            replace(no, old, new);
        }
        Term::Switch {
            cases,
            otherwise,
            ..
        } => {
            for k in 0..cases.len {
                replace(&mut f.cases[(cases.first + k) as usize].to, old, new);
            }
            if let Otherwise::Goto { to } = otherwise {
                replace(to, old, new);
            }
        }
    }
}

/// Whether the tables have room to spare for any one copy.
pub fn has_room(f: &Func) -> bool {
    may_grow(f) && f.ninsts < MAX_GROWN_INSTS / 2 && f.ncases < LISTS / 2
}

/// Whether a copy of `f` can have room, by its blocks alone.
pub fn may_grow(f: &Func) -> bool {
    f.nblocks < BLOCKS / 2
}

fn copy_onto_edge(f: &Func, out: &mut Func, origins: &mut [Origin], edge: Copied) -> Label
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × CopyOk f.now out.old edge
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let new = build::label(out);
    origins[new.id as usize] = Origin::From { block: edge.to };
    build::start(out, new);
    let mut block = &f.blocks[edge.to.id as usize];
    edit::copy_insts(f, out, block.insts);
    let mut left = edge.blocks - 1;
    while let Term::Jump { to } = block.term {
        if left == 0 {
            break;
        }
        left -= 1;
        block = &f.blocks[to.id as usize];
        edit::copy_insts(f, out, block.insts);
    }
    let term = edit::copy_term(f, out, block.term);
    build::end(out, new, term);
    redirect(out, edge.from, edge.to, new);
    new
}

pub fn copy_all(f: &Func, out: &mut Func, origins: &mut [Origin], copies: &Copies)
    requires { Good f.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut k = 0;
    while k < copies.count && k < COPIES && has_room(out) {
        let edge = copies.list[k];
        if (edge.to.id as usize) < f.nblocks
            && (edge.from.id as usize) < out.nblocks
            && edge.blocks > 0
            && !ends_idle(f, edge.from)
        {
            copy_onto_edge(f, out, origins, edge);
        }
        k += 1;
    }
}

/// The most rows of a block that is copied with a return, and about the most moves after the call
/// before it.
const MAX_RETURN_ROWS: u32 = 8;

/// How many rows at the end of the run are moves, as far as `MAX_RETURN_ROWS` and one more.
fn last_moves(f: &Func, insts: Run) -> u32
    requires { Sized f.now × Within_ insts f.now.ninsts }
    ensures { result ≤ insts.len }
{
    let mut count = 0;
    while count < insts.len && count <= MAX_RETURN_ROWS {
        match f.insts[(insts.first + insts.len - 1 - count) as usize] {
            Inst::Nop | Inst::Move { .. } | Inst::AssumeFits { .. } => count += 1,
            _ => return count,
        }
    }
    count
}

/// How many results the last call gives, if only moves follow it.
fn last_results(f: &Func, insts: Run) -> Option<u32>
    requires { Sized f.now × Within_ insts f.now.ninsts }
{
    let moves = last_moves(f, insts);
    if moves == insts.len {
        return None;
    }
    let last = f.insts[(insts.first + insts.len - 1 - moves) as usize];
    match last {
        Inst::Call { results, .. } => Some(results.len),
        _ => None,
    }
}

const MAX_RETURN_BLOCKS: u32 = 3;

/// How many blocks of moves lead from `start` to a return of at most `words` values, or 0.
fn blocks_to_return(f: &Func, start: Label, words: u32) -> u32
    requires { Good f.now × (start.id < f.now.nblocks) }
{
    let mut at = start;
    for count in 1..MAX_RETURN_BLOCKS + 1 {
        let block = f.blocks[at.id as usize];
        if block.insts.len > MAX_RETURN_ROWS || last_moves(f, block.insts) < block.insts.len {
            return 0;
        }
        match block.term {
            Term::Return { values } if values.len <= words => return count,
            Term::Jump { to } => at = to,
            _ => return 0,
        }
    }
    0
}

/// The way from a block that ends in a call to a return, if it only moves values.
fn return_after_call(f: &Func, from: Label) -> Option<Copied>
    requires { Good f.now × (from.id < f.now.nblocks) }
    ensures { CopyIn f.now result }
{
    let block = f.blocks[from.id as usize];
    let Term::Jump { to } = block.term else {
        return None;
    };
    let words = last_results(f, block.insts)?;
    let blocks = blocks_to_return(f, to, words);
    if blocks == 0 {
        return None;
    }
    Some(Copied { from, to, blocks })
}

pub fn has_return_after_call(f: &Func) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        if return_after_call(f, Label { id: b as u32 }).is_some() {
            return true;
        }
    }
    false
}

/// Gives each call that a return follows a copy of that return, so that it can become a jump.
pub fn part_returns(f: &Func, out: &mut Func, origins: &mut [Origin])
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..f.nblocks {
        if let Some(edge) = return_after_call(f, Label { id: b as u32 }) {
            if has_room(out) {
                copy_onto_edge(f, out, origins, edge);
            }
        }
    }
}

/// Limits on a loop head that rotation copies: instructions that are code, and rows.
const MAX_HEAD_COST: u32 = 24;

const MAX_HEAD_ROWS: u32 = 200;

fn is_short(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut cost = 0;
    for k in 0..insts.len {
        match f.insts[(insts.first + k) as usize] {
            Inst::Nop
            | Inst::Move { .. }
            | Inst::Havoc { .. }
            | Inst::AssumeFits { .. }
            | Inst::AssumeIs { .. } => {}
            Inst::Call { .. } => return false,
            _ => cost += 1,
        }
    }
    cost <= MAX_HEAD_COST && insts.len <= MAX_HEAD_ROWS
}

/// Whether the head is short and ends in an exit test, and some latch jumps to it.
fn tests_first(f: &Func, analyses: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed analyses.now f.now × InOrder analyses.now.graph head.id }
{
    let block = &f.blocks[head.id as usize];
    let Term::Branch { yes, no, .. } = block.term else {
        return false;
    };
    let leaves = analyses.loops.contains(&analyses.graph, head, yes)
        != analyses.loops.contains(&analyses.graph, head, no);
    if !leaves {
        return false;
    }
    for k in 0..analyses.graph.npreds(head) {
        let p = analyses.graph.pred(head, k);
        if let Term::Jump { .. } = f.blocks[p.id as usize].term {
            if analyses.loops.contains(&analyses.graph, head, p) {
                return is_short(f, block.insts);
            }
        }
    }
    false
}

/// Gives each back edge a copy of the head, or one copy to all of them if `shared`.
fn copy_head(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &Analyses,
    head: Label,
    shared: bool,
)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
        × InOrder analyses.now.graph head.id
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut first = None;
    for k in 0..analyses.graph.npreds(head) {
        let from = analyses.graph.pred(head, k);
        if !analyses.loops.contains(&analyses.graph, head, from) {
            continue;
        }
        if let Some(copy) = first {
            redirect(out, from, head, copy);
            continue;
        }
        let edge = Copied {
            from,
            to: head,
            blocks: 1,
        };
        let copy = copy_onto_edge(f, out, origins, edge);
        if shared {
            first = Some(copy);
        }
    }
}

/// Makes each loop test at its end. One that `maps` names keeps one way round, where its arms meet.
pub fn rotate(f: &Func, out: &mut Func, origins: &mut [Origin], analyses: &Analyses, maps: &Maps)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let head = analyses.graph.order[i];
        i += 1;
        if !analyses.loops.is_head[head.id as usize] || !tests_first(f, analyses, head) {
            continue;
        }
        copy_head(f, out, origins, analyses, head, maps.has(analyses, head));
    }
}

fn ends_at_number(test: Test) -> bool {
    matches!(
        test,
        Test::Int {
            rhs: Operand::Imm { .. },
            ..
        }
    )
}

/// Whether the head only reads its phis and tests whether to leave. A loop that ends at a number
/// stays as `vector` and unrolling take it.
fn only_tests(f: &Func, analyses: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed analyses.now f.now × InOrder analyses.now.graph head.id }
{
    let block = &f.blocks[head.id as usize];
    let Term::Branch { test, yes, no } = block.term else {
        return false;
    };
    let leaves = analyses.loops.contains(&analyses.graph, head, yes)
        != analyses.loops.contains(&analyses.graph, head, no);
    leaves && !ends_at_number(test) && last_moves(f, block.insts) == block.insts.len
}

/// Copies such a head onto the ways back, where the test before it may decide its own.
pub fn rotate_tests(f: &Func, out: &mut Func, origins: &mut [Origin], analyses: &Analyses)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let head = analyses.graph.order[i];
        i += 1;
        if !analyses.loops.is_head[head.id as usize] || !only_tests(f, analyses, head) {
            continue;
        }
        copy_head(f, out, origins, analyses, head, false);
    }
}

pub fn insert_preheaders(out: &mut Func, origins: &mut [Origin], analyses: &Analyses)
    requires {
        ((h : Func) × Good h × Analyzed analyses.now h × (h.nblocks ≤ out.old.nblocks))
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let head = analyses.graph.order[i];
        i += 1;
        if !analyses.loops.is_head[head.id as usize] {
            continue;
        }
        let entry = way_to(out, origins, head);
        for k in 0..analyses.graph.npreds(head) {
            let from = analyses.graph.pred(head, k);
            if !analyses.loops.contains(&analyses.graph, head, from) {
                redirect(out, from, head, entry);
            }
        }
    }
}

/// Whether `chain` wants a block before some head.
pub fn wants_front(f: &Func, analyses: &Analyses, chain: &mut Chain) -> bool
    requires { Good f.now × Analyzed analyses.now f.now × ChainReady chain.old }
    ensures { ChainReady chain.new }
{
    if !may_grow(f) {
        return false;
    }
    for i in 0..analyses.graph.norder {
        let head = analyses.graph.order[i];
        if analyses.loops.is_head[head.id as usize] && chain.forks_at(f, &analyses.loops, head) {
            return true;
        }
    }
    false
}

/// Puts an empty block on every edge into each head that `chain` wants one for. Returns whether it
/// put any.
pub fn insert_fronts(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &Analyses,
    chain: &mut Chain,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × (f.now.nblocks ≤ out.old.nblocks)
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × ChainReady chain.old
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) × ChainReady chain.new }
{
    let mut any = false;
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let head = analyses.graph.order[i];
        i += 1;
        if !analyses.loops.is_head[head.id as usize] || !chain.forks_at(f, &analyses.loops, head) {
            continue;
        }
        let front = way_to(out, origins, head);
        for k in 0..analyses.graph.npreds(head) {
            redirect(out, analyses.graph.pred(head, k), head, front);
        }
        any = true;
    }
    any
}

/// Puts an empty block on the edges from the block to the head.
fn enter_by_new_block(f: &Func, out: &mut Func, origins: &mut [Origin], b: usize, head: Label)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (b < f.now.nblocks)
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    if !goes_to(f, &f.blocks[b].term, head) {
        return;
    }
    let new = way_to(out, origins, head);
    redirect(out, Label { id: b as u32 }, head, new);
}

/// A join with more ways in takes too many copies of a load.
const MAX_WAYS_IN: u32 = 4;

/// Whether the block has a few ways in, each of them a jump or a way out of a loop.
fn is_plain_join(f: &Func, analyses: &Analyses, b: Label) -> bool
    requires { Linked analyses.now.graph × InOrder analyses.now.graph b.id }
{
    let ways = analyses.graph.npreds(b);
    if ways < 2 || ways > MAX_WAYS_IN {
        return false;
    }
    for k in 0..ways {
        let p = analyses.graph.pred(b, k);
        if let Term::Jump { .. } = f.blocks[p.id as usize].term {
            continue;
        }
        if analyses.loops.depth[p.id as usize] <= analyses.loops.depth[b.id as usize] {
            return false;
        }
    }
    true
}

/// Whether the block lies in a loop and has a few ways in, one of them from the block above it,
/// straight or by an empty block.
fn is_next_join(f: &Func, analyses: &Analyses, b: Label) -> bool
    requires { Linked analyses.now.graph × InOrder analyses.now.graph b.id }
{
    let ways = analyses.graph.npreds(b);
    if ways < 2 || ways > MAX_WAYS_IN || analyses.loops.depth[b.id as usize] == 0 {
        return false;
    }
    let above = analyses.dom.idom[b.id as usize];
    for k in 0..ways {
        let p = analyses.graph.pred(b, k).id as usize % BLOCKS;
        if p == above.id as usize
            || (f.blocks[p].insts.len == 0 && analyses.dom.idom[p].id == above.id)
        {
            return true;
        }
    }
    false
}

fn suits(f: &Func, analyses: &Analyses, b: Label, kind: Carrying) -> bool
    requires { Linked analyses.now.graph × InOrder analyses.now.graph b.id }
{
    let is_head = analyses.loops.is_head[b.id as usize % BLOCKS];
    match kind {
        Carrying::Turns => is_head,
        Carrying::Copies => !is_head && is_plain_join(f, analyses, b),
        Carrying::Updates => !is_head && is_next_join(f, analyses, b),
        Carrying::Shared => {
            let depth = analyses.loops.depth[b.id as usize % BLOCKS];
            !is_head && depth > 0 && analyses.graph.npreds(b) > 1
        }
    }
}

/// Plans the load of the block, if it has one of that kind to carry, and puts a new block on every
/// edge in. Returns whether it did.
fn plan_head(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &Analyses,
    plans: &mut Plans,
    head: Label,
    kind: Carrying,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
        × PlansFit plans.old
        × InOrder analyses.now.graph head.id
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) × PlansFit plans.new }
{
    if head.id == ENTRY.id {
        return false;
    }
    if !suits(f, analyses, head, kind) {
        return false;
    }
    if let Some(load) = carried::find(f, analyses, head, kind) {
        plans.of[head.id as usize] = Some(load);
        for b in 0..f.nblocks {
            enter_by_new_block(f, out, origins, b, head);
        }
        return true;
    }
    false
}

/// Whether some block has a load of that kind to carry.
pub fn finds_load(f: &Func, analyses: &Analyses, kind: Carrying) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    for i in 0..analyses.graph.norder {
        let b = analyses.graph.order[i];
        if suits(f, analyses, b, kind) {
            if let Some(_) = carried::find(f, analyses, b, kind) {
                return true;
            }
        }
    }
    false
}

/// Plans each load of that kind. Returns whether it planned one.
pub fn plan_loads(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &Analyses,
    plans: &mut Plans,
    kind: Carrying,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
        × PlansFit plans.old
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) × PlansFit plans.new }
{
    let mut any = false;
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let head = analyses.graph.order[i];
        any |= plan_head(f, out, origins, analyses, plans, head, kind);
        i += 1;
    }
    any
}

/// Takes the edges from each block that is not reached.
pub fn end_unreached(out: &mut Func, origins: &mut [Origin], g: &Graph)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) × Linked g.now }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..out.nblocks {
        if !in_order(g, Label { id: b as u32 }) {
            origins[b] = Origin::Inserted;
            out.blocks[b].insts.len = 0;
            out.blocks[b].term = Term::Stuck;
        }
    }
}

/// Whether the nth edge into `to` leaves a loop. Two edges from one block count once.
fn is_exit(analyses: &Analyses, to: Label, nth: u32) -> bool
    requires {
        Linked analyses.now.graph
        × InOrder analyses.now.graph to.id
        × (nth < len_at analyses.now.graph to.id)
    }
{
    let from = analyses.graph.pred(to, nth);
    analyses.loops.depth[from.id as usize] > analyses.loops.depth[to.id as usize]
        && (nth == 0 || analyses.graph.pred(to, nth - 1).id != from.id)
}

/// Whether several edges lead to a block into which something may be live.
fn is_shared(f: &Func, analyses: &Analyses, to: Label) -> bool
    requires { to.id < BLOCKS }
{
    match f.blocks[to.id as usize].term {
        Term::Stuck => false,
        _ => analyses.graph.npreds(to) > 1,
    }
}

fn insert_exits_to(out: &mut Func, origins: &mut [Origin], analyses: &Analyses, to: Label)
    requires {
        ((h : Func) × Good h × Analyzed analyses.now h × (h.nblocks ≤ out.old.nblocks))
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × InOrder analyses.now.graph to.id
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut k = 0;
    while k < analyses.graph.npreds(to) && has_room(out) {
        if is_exit(analyses, to, k) {
            let exit = way_to(out, origins, to);
            redirect(out, analyses.graph.pred(to, k), to, exit);
        }
        k += 1;
    }
}

/// Gives each edge that leaves a loop for a block with other edges into it a block of its own, so
/// that allocation has a place for what must run only where the loop ends.
pub fn insert_exits(f: &Func, out: &mut Func, origins: &mut [Origin], analyses: &Analyses)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    for i in 0..analyses.graph.norder {
        let to = analyses.graph.order[i];
        if is_shared(f, analyses, to) {
            insert_exits_to(out, origins, analyses, to);
        }
    }
}
