// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ladder of tests after which each way loads a word of which a later test reads a part, as a
//! comparison by several keys does before the item moves. The load can rise above the
//! ladder, one test at a time, and the tests then wait for no load.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::blocks::write_memory;
use ids::{Label, Run};
use machine::Width;
use mid::{Addr, Func, Inst, Term};
use mid_flow::graph::Graph;
use mid_func::operand::{same_addr, same_start};
use support::word;

/// The most ways into an arm.
const MAX_WAYS: u32 = 3;

/// Whether the rows load the word before they write memory.
fn loads(f: &Func, rows: Run, w: Width, at: Addr) -> bool
    requires { Good f.now × Within_ rows f.now.ninsts }
{
    for row in rows.first..rows.first + rows.len {
        let line = f.insts[row as usize];
        match line {
            Inst::Load { w: own, addr, .. } if own == w && same_addr(addr, at) => return true,
            Inst::Store { .. } | Inst::Call { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => {
                return false;
            }
            _ => {}
        }
    }
    false
}

/// Whether the rows load a part of the word.
fn loads_part(f: &Func, rows: Run, w: Width, at: Addr) -> bool
    requires { Good f.now × Within_ rows f.now.ninsts }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Load { w: own, addr, .. } = f.insts[row as usize] {
            let from = addr.disp as i64 - at.disp as i64;
            let end = from + word::bytes(own) as i64;
            let is_inside = 0 <= from && end <= word::bytes(w) as i64;
            if is_inside && same_start(addr, at) {
                return true;
            }
        }
    }
    false
}

/// Whether only a test leads to the block.
fn follows_test(f: &Func, g: &Graph, b: Label) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id }
{
    if g.npreds(b) != 1 {
        return false;
    }
    let above = g.pred(b, 0).id as usize;
    above < f.nblocks && matches!(f.blocks[above].term, Term::Branch { .. })
}

/// Whether few ways lead to the block, none writes memory, and one that stands behind a test loads
/// a part of the word.
fn follows_part(f: &Func, g: &Graph, b: Label, w: Width, at: Addr) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id }
{
    let mut found = false;
    if g.npreds(b) > MAX_WAYS {
        return false;
    }
    for k in 0..g.npreds(b) {
        let from = g.pred(b, k);
        if from.id as usize >= f.nblocks {
            return false;
        }
        let rows = f.blocks[from.id as usize].insts;
        if write_memory(f, rows) {
            return false;
        }
        found |= follows_test(f, g, from) && loads_part(f, rows, w, at);
    }
    found
}

/// Whether each way into the block is an arm that only a test leads to.
fn joins_arms(f: &Func, g: &Graph, b: Label) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id }
{
    for k in 0..g.npreds(b) {
        let from = g.pred(b, k);
        if from.id as usize >= f.nblocks || !follows_test(f, g, from) {
            return false;
        }
        let Term::Jump { .. } = f.blocks[from.id as usize].term else {
            return false;
        };
    }
    true
}

/// Whether the other way into the block after the arm loads the word too.
fn has_twin(f: &Func, g: &Graph, arm: Label, w: Width, at: Addr) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now arm.id × (arm.id < f.now.nblocks) }
{
    let Term::Jump { to } = f.blocks[arm.id as usize].term else {
        return false;
    };
    if g.npreds(to) != 2 {
        return false;
    }
    let first = g.pred(to, 0);
    let other = if first.id == arm.id {
        g.pred(to, 1)
    } else {
        first
    };
    (other.id as usize) < f.nblocks && loads(f, f.blocks[other.id as usize].insts, w, at)
}

/// Whether each way from the ladder above the block leads to such a load.
pub fn is_shared(f: &Func, g: &Graph, b: Label, w: Width, at: Addr) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id × (b.id < f.now.nblocks) }
{
    follows_part(f, g, b, w, at) && (joins_arms(f, g, b) || has_twin(f, g, b, w, at))
}
