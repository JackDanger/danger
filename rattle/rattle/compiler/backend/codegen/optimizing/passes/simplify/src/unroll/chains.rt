// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the early unrolling left a loop as a chain of blocks, which `vector` takes as one block
//! once they are joined.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use ids::Label;
use machine::Width;
use mid::{BLOCKS, Func, Index, Inst, Term};

/// The most blocks that such a chain has.
const MAX_CHAIN: u32 = 64;

fn stores_narrow_lanes(f: &Func, block: Label) -> bool
    requires { Good f.now × (block.id < f.now.nblocks) }
{
    let insts = f.blocks[block.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Store { w, addr, .. } = f.insts[row as usize] {
            if let Index::Scaled { .. } = addr.index {
                if w != Width::W64 {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether blocks that one jump joins lead from the head back to it, and store narrow lanes by an
/// index.
pub fn is_chain(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    let mut at = head;
    let mut narrow = false;
    for step in 0..MAX_CHAIN {
        if at.id as usize >= f.nblocks {
            return false;
        }
        narrow |= stores_narrow_lanes(f, at);
        let block = f.blocks[at.id as usize];
        let term = block.term;
        match term {
            Term::Jump { to }
                if to.id != head.id && (to.id as usize) < BLOCKS && a.graph.npreds(to) == 1 => {
                at = to
            }
            Term::Branch { yes, no, .. } => {
                return step > 0 && narrow && (yes.id == head.id || no.id == head.id);
            }
            _ => return false,
        }
    }
    false
}

/// Whether the turns copied before the loop enter it by a test, so that no block can count its
/// turns.
fn lacks_entry(f: &Func, a: &Analyses, head: Label) -> bool {
    let entry = a.dom.idom[head.id as usize % BLOCKS];
    matches!(
        f.blocks[entry.id as usize % BLOCKS].term,
        Term::Branch { .. }
    )
}

/// The most blocks with a test in a way that `vector::chain` follows, with room for two more.
const MAX_TESTS: u32 = 38;

/// A way through this many blocks is worth joining.
const LONG_WAY: u32 = 16;

/// The one block of the loop to which the block leads.
fn onward(f: &Func, a: &Analyses, head: Label, from: Label) -> Option<Label>
    requires { Good f.now × (from.id < f.now.nblocks) }
{
    let term = f.blocks[from.id as usize].term;
    match term {
        Term::Jump { to } => Some(to),
        Term::Branch { yes, no, .. } => match (a.loops.is_in(head, yes), a.loops.is_in(head, no)) {
            (true, false) => Some(yes),
            (false, true) => Some(no),
            _ => None,
        },
        _ => None,
    }
}

/// Whether one way leads round the loop, long by its jumps.
fn is_long_way(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now }
{
    let (mut at, mut tests) = (head, 0);
    for step in 0..2 * MAX_CHAIN {
        if at.id as usize >= f.nblocks || tests > MAX_TESTS {
            return false;
        }
        let term = &f.blocks[at.id as usize].term;
        tests += matches!(*term, Term::Branch { .. }) as u32;
        let Some(next) = onward(f, a, head, at) else {
            return false;
        };
        if next.id == head.id {
            return step >= LONG_WAY && tests > 1 && (step < MAX_CHAIN || tests >= LONG_WAY);
        }
        at = next;
    }
    false
}

pub fn has_chained_loop(f: &Func, a: &Analyses) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    for i in 0..a.graph.norder {
        let head = a.graph.order[i];
        if !a.loops.is_head[head.id as usize] {
            continue;
        }
        if is_chain(f, a, head) || lacks_entry(f, a, head) || is_long_way(f, a, head) {
            return true;
        }
    }
    false
}
