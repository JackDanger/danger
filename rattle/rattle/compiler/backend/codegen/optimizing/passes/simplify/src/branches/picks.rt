// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a switch that only picks numbers in the form that a table can replace: threading copies no
//! code into its arms, and copies the moves that stand between an arm and the join.

ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::diamonds::Threaded;
use crate::walk::threading::{Copied, Copies};
use expand::picks::{case_to, may_be_table, table_join};
use ids::{Label, Run};
use mid::{BLOCKS, Func, INSTS, Inst, Otherwise, Term};

/// Whether some switch only picks numbers.
pub fn has_table(f: &Func) -> bool {
    for b in 0..f.nblocks.min(BLOCKS) {
        if table_join(f, f.blocks[b].term).is_some() {
            return true;
        }
    }
    false
}

/// A longer block is not worth a look.
const MAX_MOVES: u32 = 24;

/// Whether the lines are no code.
fn is_no_code(f: &Func, insts: Run) -> bool {
    if insts.len > MAX_MOVES {
        return false;
    }
    for k in 0..insts.len {
        match f.insts[(insts.first as usize + k as usize) % INSTS] {
            Inst::Nop | Inst::Move { .. } | Inst::Havoc { .. } | Inst::AssumeFits { .. } => {}
            _ => return false,
        }
    }
    true
}

/// How many of the first `most` blocks from `start` only move.
fn free_blocks(f: &Func, start: Label, most: u32) -> u32 {
    let mut at = start;
    for count in 0..most {
        let block = f.blocks[at.id as usize % BLOCKS];
        if !is_no_code(f, block.insts) {
            return count;
        }
        let Term::Jump { to } = block.term else {
            return count + 1;
        };
        at = to;
    }
    most
}

/// The most blocks of moves between an arm and the join.
const MAX_JUMPS: u32 = 3;

/// Where the jumps from an arm end, and how many blocks of moves they pass after it.
#[derive(Clone, Copy)]
struct Way {
    end: Label,
    passed: u32,
}

fn way_from(f: &Func, a: &Analyses, arm: Label) -> Option<Way> {
    let Term::Jump { to } = f.blocks[arm.id as usize % BLOCKS].term else {
        return None;
    };
    let mut end = to;
    for passed in 0..MAX_JUMPS {
        let block = f.blocks[end.id as usize % BLOCKS];
        match block.term {
            Term::Jump { to: next }
                if is_no_code(f, block.insts) && !a.loops.is_head[end.id as usize % BLOCKS] => {
                end = next
            }
            _ => return Some(Way { end, passed }),
        }
    }
    None
}

/// Whether the arms only compute from numbers, and come to one block past moves.
fn arms_meet(f: &Func, a: &Analyses, cases: Run) -> Option<Label> {
    if !may_be_table(f, cases) {
        return None;
    }
    let join = way_from(f, a, case_to(f, cases, 0))?.end;
    for k in 0..cases.len {
        if way_from(f, a, case_to(f, cases, k))?.end.id != join.id {
            return None;
        }
    }
    Some(join)
}

fn ends_in_picks(f: &Func, a: &Analyses, b: Label) -> bool {
    match f.blocks[b.id as usize % BLOCKS].term {
        Term::Switch { cases, .. } => arms_meet(f, a, cases).is_some(),
        _ => false,
    }
}

/// An arm may lie below a test of what the switch picked, which threading decides.
const MAX_LEVELS: u32 = 3;

/// Whether the block ends in such a switch, or only blocks of moves lie between one and its end.
fn leads_to_join(f: &Func, a: &Analyses, b: Label) -> bool {
    let mut at = b;
    for counter in 0..MAX_LEVELS {
        if ends_in_picks(f, a, at) {
            return true;
        }
        if !is_no_code(f, f.blocks[at.id as usize % BLOCKS].insts) {
            return false;
        }
        at = a.dom.idom[at.id as usize % BLOCKS];
    }
    false
}

/// Drops each copy of code onto a way from such a switch to its join.
fn spare(f: &Func, a: &Analyses, copies: &mut Copies)
    ensures { OnlyListed copies.old copies.new }
{
    for k in 0..copies.take_all() {
        let edge = copies.list[k];
        let free = free_blocks(f, edge.to, edge.blocks);
        if free == edge.blocks || !leads_to_join(f, a, edge.from) {
            copies.keep(edge);
        }
    }
}

/// Proposes the copy that brings the arm to the join in one jump.
fn shorten(
    f: &Func,
    a: &Analyses,
    copies: &mut Copies,
    ends: &mut Threaded,
    arm: Label,
    join: Label,
)
    ensures { OnlyListed copies.old copies.new }
{
    let Term::Jump { to } = f.blocks[arm.id as usize % BLOCKS].term else {
        return;
    };
    let Some(way) = way_from(f, a, arm) else {
        return;
    };
    if way.passed > 0 && way.end.id == join.id && !ends.is_left(arm) {
        let (from, blocks) = (arm, way.passed);
        ends.add(copies, Copied { from, to, blocks });
    }
}

fn shorten_all(
    f: &Func,
    a: &Analyses,
    copies: &mut Copies,
    ends: &mut Threaded,
    cases: Run,
    otherwise: Otherwise,
)
    ensures { OnlyListed copies.old copies.new }
{
    let Some(join) = arms_meet(f, a, cases) else {
        return;
    };
    for k in 0..cases.len {
        shorten(f, a, copies, ends, case_to(f, cases, k), join);
    }
    if let Otherwise::Goto { to } = otherwise {
        shorten(f, a, copies, ends, to, join);
    }
}

/// Changes what threading proposed for the arms of such switches.
pub fn keep(f: &Func, a: &Analyses, copies: &mut Copies, ends: &mut Threaded)
    requires { Good f.now }
    ensures { OnlyListed copies.old copies.new }
{
    spare(f, a, copies);
    ends.fill(f, copies);
    for i in 0..a.graph.norder.min(BLOCKS) {
        if let Term::Switch {
            cases,
            otherwise,
            ..
        } = f.blocks[a.graph.order[i].id as usize % BLOCKS].term
        {
            shorten_all(f, a, copies, ends, cases, otherwise);
        }
    }
}
