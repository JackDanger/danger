// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives the arms of a chain of tests a block of their own to meet in, where they go to a block
//! that other code reaches too. Also parts a block that picks values from what several ways bring,
//! so that each way's copy tests its own value. See `walk::deciding::lookup`.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use CopyOk, Grew, TwiceIn };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{is_empty, way_to};
use crate::branches::copies::{has_room, may_grow, redirect};
use crate::branches::heads;
use crate::branches::leaves::Leaves;
use crate::branches::spans::moves_briefly;
use crate::cleanup::tidy::past_empty;
use crate::edit;
use crate::walk::deciding::lookup::chain::{
    KEYS, MIN_ARMS, is_arm, successor, tested_by, tests_again,
};
use crate::walk::threading::Copied;
use check_reshape::Origin;
use ids::{Label, Run};
use mid::{BLOCKS, Func, INSTS, Inst, Operand, Reg, Term, Test};
use mid_flow::graph::{EDGES, Graph};
use mid_func::build;
use mid_func::operand::is_imm;
use mid_func::regs::{edge, edges};
use support::run;

/// A count past what any chain has, which rules the chain out.
const TOO_MANY: u32 = 1 << 16;

/// The arms below the tests at `root`. One that does not jump to `merge` counts as `TOO_MANY`.
fn count_arms(f: &Func, g: &Graph, root: Label, merge: Label) -> u32
    requires { Good f.now × Flowing f.now g.now × InOrder g.now root.id }
    ensures { result ≤ 65536 }
{
    let mut leaves = Leaves::below(root);
    for count in 0..TOO_MANY {
        let Some(to) = leaves.next(f, g) else {
            return count;
        };
        if g.npreds(to) != 1 || !is_arm(f, to) || successor(f, to).id != merge.id {
            return TOO_MANY;
        }
    }
    TOO_MANY
}

fn redirect_arms(f: &Func, g: &Graph, out: &mut Func, root: Label, new: Label)
    requires {
        Good f.now
        × Flowing f.now g.now
        × InOrder g.now root.id
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
    }
    ensures { Grew out.old out.new }
{
    let mut leaves = Leaves::below(root);
    // Each leaf is at the end of an edge of its own.
    for counter in 0..EDGES {
        let Some(to) = leaves.next(f, g) else {
            return;
        };
        redirect(out, to, successor(f, to), new);
    }
}

/// Where the first arm below `root` jumps, or the last block reached if the walk finds no arm.
fn first_merge(f: &Func, g: &Graph, root: Label) -> Label
    requires { Good f.now × Flowing f.now g.now × InOrder g.now root.id }
    ensures { result.id < f.now.nblocks }
{
    let mut at = root;
    for counter in 0..KEYS {
        let term = &f.blocks[at.id as usize].term;
        if edges(term) == 0 {
            return at;
        }
        at = edge(f, term, 0);
        if !tests_again(f, g, at) {
            return successor(f, at);
        }
    }
    at
}

fn shares_merge(f: &Func, analyses: &Analyses, root: Label, merge: Label) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × InOrder analyses.now.graph root.id
        × (merge.id < f.now.nblocks)
    }
{
    let arms = count_arms(f, &analyses.graph, root, merge);
    MIN_ARMS <= arms && arms < analyses.graph.npreds(merge)
}

fn starts_chain(f: &Func, g: &Graph, b: Label) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id }
{
    match tested_by(&f.blocks[b.id as usize].term) {
        None => false,
        Some(_) => !tests_again(f, g, b),
    }
}

/// Whether some chain needs a block.
pub fn finds_chain(f: &Func, analyses: &Analyses) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    if !may_grow(f) {
        return false;
    }
    for i in 0..analyses.graph.norder {
        let root = analyses.graph.order[i];
        if starts_chain(f, &analyses.graph, root) {
            let merge = first_merge(f, &analyses.graph, root);
            if shares_merge(f, analyses, root, merge) {
                return true;
            }
        }
    }
    false
}

/// Adds to `out`, a copy of `f`, a block for each chain that needs one, and returns whether it did.
pub fn insert(f: &Func, out: &mut Func, origins: &mut [Origin], analyses: &Analyses) -> bool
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
    let mut inserted = false;
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let root = analyses.graph.order[i];
        i += 1;
        if !starts_chain(f, &analyses.graph, root) {
            continue;
        }
        let merge = first_merge(f, &analyses.graph, root);
        if shares_merge(f, analyses, root, merge) {
            let new = way_to(out, origins, merge);
            redirect_arms(f, &analyses.graph, out, root, new);
            inserted = true;
        }
    }
    inserted
}

/// The second of two tests of one register in a row, and the block to which both may go.
#[derive(Clone, Copy)]
struct Twice {
    second: Label,
    outside: Label,
}

/// Such tests from `b` on, where the second block holds moves that keep a rule from joining them.
fn tested_twice(f: &Func, g: &Graph, b: Label) -> Option<Twice>
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id }
    ensures { TwiceIn f.now result }
{
    let Term::Branch { yes, no, .. } = f.blocks[b.id as usize].term else {
        return None;
    };
    let (second, outside) = if tests_again(f, g, yes) {
        (yes, no)
    } else {
        (no, yes)
    };
    let Term::Branch {
        yes: one,
        no: other,
        ..
    } = f.blocks[second.id as usize].term
    else {
        return None;
    };
    let leaves = (one.id == outside.id) != (other.id == outside.id);
    if leaves && tests_again(f, g, second) && !is_empty(f, second) {
        Some(Twice { second, outside })
    } else {
        None
    }
}

/// Whether there are such tests.
fn finds_twice(f: &Func, g: &Graph) -> bool
    requires { Good f.now × Flowing f.now g.now }
{
    if !may_grow(f) {
        return false;
    }
    for i in 0..g.norder {
        if tested_twice(f, g, g.order[i]).is_some() {
            return true;
        }
    }
    false
}

fn tests_number(f: &Func, b: Label) -> bool {
    let Term::Branch { test, .. } = f.blocks[b.id as usize % BLOCKS].term else {
        return false;
    };
    match test {
        Test::Int { rhs, .. } => is_imm(rhs),
        Test::Float { .. } => false,
    }
}

/// Whether two such tests are of numbers, with moves alone between them, so that they are one.
pub fn finds_span(f: &Func, g: &Graph) -> bool
    requires { Good f.now × Flowing f.now g.now }
{
    if !may_grow(f) {
        return false;
    }
    for i in 0..g.norder {
        let b = g.order[i];
        if let Some(pair) = tested_twice(f, g, b) {
            if tests_number(f, b) && tests_number(f, pair.second) && moves_briefly(f, pair.second) {
                return true;
            }
        }
    }
    false
}

/// Whether there are such tests, or with `spans` such tests that are one.
pub fn finds_pair(f: &Func, g: &Graph, spans: bool) -> bool
    requires { Good f.now × Flowing f.now g.now }
{
    if spans {
        finds_span(f, g)
    } else {
        finds_twice(f, g)
    }
}

/// Gives the two ways out of such tests a block of their own, which then takes the moves. Returns
/// whether it added any to `out`, a copy of `f`.
pub fn gather(f: &Func, out: &mut Func, origins: &mut [Origin], g: &Graph) -> bool
    requires {
        Good f.now
        × Flowing f.now g.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut any = false;
    let mut i = 0;
    while i < g.norder && has_room(out) {
        let b = g.order[i];
        i += 1;
        let Some(pair) = tested_twice(f, g, b) else {
            continue;
        };
        let new = way_to(out, origins, pair.outside);
        redirect(out, b, pair.outside, new);
        redirect(out, pair.second, pair.outside, new);
        any = true;
    }
    any
}

/// The most lines that pick, and the most blocks, in a copy that `part` makes.
const MAX_PICKS: u32 = 4;

const MAX_PARTED: u32 = 6;

/// The most ways into a block that is parted.
const MAX_WAYS: u32 = 3;

/// How many lines of the block pick a value, or more than `MAX_PICKS` if a line does more.
fn picks_in(f: &Func, b: Label) -> u32
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures { result ≤ 5 }
{
    let insts = f.blocks[b.id as usize].insts;
    let mut count = 0;
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        match inst {
            Inst::Nop | Inst::Move { .. } => {}
            Inst::Set { .. } | Inst::Select { .. } if count < MAX_PICKS => count += 1,
            _ => return MAX_PICKS + 1,
        }
    }
    count
}

/// The block that every edge of `b` comes to through empty blocks, or else `b`.
fn onward(f: &Func, b: Label) -> Label
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    let term = &f.blocks[b.id as usize].term;
    let count = edges(term);
    if count < 2 {
        return successor(f, b);
    }
    let first = past_empty(f, edge(f, term, 0));
    for k in 1..count {
        if past_empty(f, edge(f, term, k)).id != first.id {
            return b;
        }
    }
    first
}

/// How many blocks from `b` on only pick values, up to the last test whose arms are now empty.
fn picking_blocks(f: &Func, g: &Graph, b: Label) -> u32
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let mut at = b;
    let mut picks = 0;
    let mut found = 0;
    for blocks in 0..MAX_PARTED {
        picks += picks_in(f, at);
        let next = onward(f, at);
        if picks > MAX_PICKS || next.id == at.id {
            return found;
        }
        let jumps = successor(f, at).id != at.id;
        if jumps && g.npreds(next) > 1 {
            return found;
        }
        if !jumps && picks > 0 {
            found = blocks + 1;
        }
        at = next;
    }
    found
}

/// Whether each way into the block is empty, so that the ways bring nothing.
fn comes_by_empty(f: &Func, g: &Graph, to: Label) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now to.id }
{
    for k in 0..g.npreds(to) {
        if !is_empty(f, g.pred(to, k)) {
            return false;
        }
    }
    true
}

fn copy_picks(f: &Func, out: &mut Func, origins: &mut [Origin], edge: Copied)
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
    let mut at = edge.to;
    for counter in 0..edge.blocks {
        edit::copy_insts(f, out, f.blocks[at.id as usize].insts);
        at = onward(f, at);
    }
    build::end(out, new, Term::Jump { to: at });
    redirect(out, edge.from, edge.to, new);
}

/// Which joins are parted.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Parting {
    /// Those whose tests have just lost their arms.
    Tested,
    /// Those that only test what the ways bring against a number, and jump to another join.
    Asked,
    /// Those that `heads` has cut from the code after them.
    Cut,
}

fn is_moved(f: &Func, insts: Run, r: Reg) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, .. } = f.insts[row as usize] {
            if dst.id == r.id {
                return true;
            }
        }
    }
    false
}

/// Whether a line tests against a number what a move of the block brought.
fn asks(f: &Func, insts: Run) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Set { test, .. } | Inst::Select { test, .. } = inst {
            if let Test::Int {
                lhs: Operand::Reg { reg },
                rhs: Operand::Imm { .. },
                ..
            } = test
            {
                if is_moved(f, insts, reg) {
                    return true;
                }
            }
        }
    }
    false
}

/// The most lines that pick in a join that is parted as `Asked`.
const MAX_ASKING: u32 = 2;

fn asks_and_joins(f: &Func, g: &Graph, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    let next = successor(f, b);
    next.id != b.id
        && g.npreds(next) > 1
        && picks_in(f, b) <= MAX_ASKING
        && run::within(insts, INSTS)
        && asks(f, insts)
}

/// How many blocks to copy onto each way into `to`.
fn blocks_to_part(f: &Func, analyses: &Analyses, to: Label, kind: Parting) -> u32
    requires { Good f.now × Analyzed analyses.now f.now × InOrder analyses.now.graph to.id }
{
    if kind == Parting::Cut {
        return heads::is_head(f, analyses, to) as u32;
    }
    let g = &analyses.graph;
    let ways = g.npreds(to);
    if ways < 2 || MAX_WAYS < ways || analyses.loops.is_head[to.id as usize] {
        return 0;
    }
    if kind == Parting::Asked {
        return if asks_and_joins(f, g, to) { 1 } else { 0 };
    }
    let blocks = picking_blocks(f, g, to);
    if blocks == 0 || comes_by_empty(f, g, to) {
        0
    } else {
        blocks
    }
}

pub fn finds_asked(f: &Func, analyses: &Analyses) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    wants_join(f, analyses, Parting::Asked)
}

/// Whether some join is to be parted, where a copy may have room.
pub fn finds_join(f: &Func, analyses: &Analyses, kind: Parting) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    may_grow(f) && wants_join(f, analyses, kind)
}

fn wants_join(f: &Func, analyses: &Analyses, kind: Parting) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    for i in 0..analyses.graph.norder {
        if blocks_to_part(f, analyses, analyses.graph.order[i], kind) > 0 {
            return true;
        }
    }
    false
}

/// Adds the copies to `out`, a copy of `f`, and returns whether it added any.
pub fn part(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &Analyses,
    kind: Parting,
) -> bool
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
    let mut parted = false;
    let mut i = 0;
    while i < analyses.graph.norder && has_room(out) {
        let to = analyses.graph.order[i];
        i += 1;
        let blocks = blocks_to_part(f, analyses, to, kind);
        if blocks == 0 {
            continue;
        }
        for k in 0..analyses.graph.npreds(to) {
            let from = analyses.graph.pred(to, k);
            copy_picks(f, out, origins, Copied { from, to, blocks });
        }
        parted = true;
    }
    parted
}
