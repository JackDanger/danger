// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `forgotten` tries. Nothing rests on it.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::cleanup::forgotten::{Tables, before, is_dropped, onward, span};
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, Operand, Reg};
use mid_flow::loops::Within;
use mid_func::regs::{edge, edges};
use support::word;

type Rows = [bool; INSTS];

/// The most passes over the blocks. A loop inside another may need one more.
const MAX_PASSES: u32 = 8;

/// How many rows above its store a havoc is looked for.
const MAX_ABOVE: usize = 8;

/// How far past its displacement an index is taken to reach.
const INDEXED: u32 = 256;

fn havocs(inst: Inst, word: Reg) -> bool {
    match inst {
        Inst::Havoc { dst } => dst.id == word.id,
        _ => false,
    }
}

/// Whether the row stores a word that may hold anything, in a block that begins at `first`.
fn stores_blank(f: &Func, first: usize, row: usize) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
{
    let Inst::Store {
        src: Operand::Reg { reg },
        ..
    } = f.insts[row]
    else {
        return false;
    };
    for above in first.max(row.saturating_sub(MAX_ABOVE))..row {
        if havocs(f.insts[above], reg) {
            return true;
        }
    }
    false
}

/// The rows of the block.
fn rows_of(f: &Func, b: usize) -> (usize, usize)
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { (result.0 ≤ result.1) × (result.1 ≤ f.now.ninsts) }
{
    let insts = f.blocks[b].insts;
    let first = insts.first as usize;
    (first, first + insts.len as usize)
}

/// The first word from `from` on to which such a word is stored.
pub fn next_part(f: &Func, from: u32) -> Option<u32>
    requires { Good f.now }
{
    let mut least = u32::MAX;
    for b in 0..f.nblocks {
        let (first, end) = rows_of(f, b);
        for row in first..end {
            if let Inst::Store { addr, .. } = f.insts[row] {
                let at = addr.disp.unsigned_abs() & !7;
                let is_fixed = matches!((addr.base, addr.index), (Base::Area, Index::None));
                if is_fixed && from <= at && at < least && stores_blank(f, first, row) {
                    least = at;
                }
            }
        }
    }
    if least < u32::MAX { Some(least) } else { None }
}

/// Writes what is dead after each row of the block, and gives what is dead before the first.
fn back_through(f: &Func, t: &mut Tables, start: u32, b: usize, last: u64) -> u64
    requires { Good f.now × (b < f.now.nblocks) }
{
    let (first, end) = rows_of(f, b);
    let mut dead = last;
    for row in (first..end).rev() {
        t.after[row] = dead;
        t.gone[row] = is_dropped(start, f.insts[row], dead);
        if !t.gone[row] {
            dead = before(start, f.insts[row], dead);
        }
    }
    dead
}

/// Returns whether some block had more. After the first pass, a block whose end is as it was stays.
fn shrink(f: &Func, a: &Analyses, t: &mut Tables, start: u32, is_first: bool) -> bool
    requires { Good f.now }
{
    let mut changed = false;
    for i in (0..a.graph.norder.min(BLOCKS)).rev() {
        let b = a.graph.order[i].id as usize;
        if b < f.nblocks {
            let last = onward(f, t, b);
            if is_first || last != t.stored[b] {
                t.stored[b] = last;
                let dead = back_through(f, t, start, b, last);
                changed |= dead != t.entry[b];
                t.entry[b] = dead;
            }
        }
    }
    changed
}

/// Fills the tables, and returns whether they let some row go.
pub fn propose(f: &Func, a: &Analyses, t: &mut Tables, start: u32) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        t.entry[b] = 0;
    }
    for row in 0..f.ninsts {
        t.after[row] = 0;
        t.gone[row] = false;
    }
    for i in 0..a.graph.norder.min(BLOCKS) {
        t.entry[a.graph.order[i].id as usize % BLOCKS] = u64::MAX;
    }
    for pass in 0..MAX_PASSES {
        if !shrink(f, a, t, start, pass == 0) {
            return t.gone[..f.ninsts].contains(&true);
        }
    }
    false
}

/// The words that a write may reach, also once its index is known.
fn reached(start: u32, addr: Addr, len: u32) -> u64 {
    let index = Index::None;
    let reach = match addr.index {
        Index::None => len,
        Index::Scaled { .. } => INDEXED,
    };
    match span(start, Addr { index, ..addr }, reach) {
        Some(it) => it.touched,
        None => 0,
    }
}

/// Marks the rows that wait, and gives the words that are stored after the last.
fn on_through(f: &Func, t: &Tables, waits: &mut Rows, start: u32, b: usize) -> u64
    requires { Good f.now × (b < f.now.nblocks) }
{
    let (first, end) = rows_of(f, b);
    let mut stored = t.stored[b];
    for row in first..end {
        let inst = f.insts[row];
        match inst {
            Inst::Store { w, addr, .. } => {
                let words = reached(start, addr, word::bytes(w));
                if stores_blank(f, first, row) {
                    waits[row] |= stored & words != 0;
                    stored &= !words;
                } else {
                    stored |= words;
                }
            }
            Inst::Copy { dst, len, .. } => stored |= reached(start, dst, len),
            Inst::Call { .. } => stored = 0,
            _ => {}
        }
    }
    stored
}

/// Returns whether a block after this one gained.
fn hand_on(f: &Func, t: &mut Tables, b: usize, stored: u64) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let term = &f.blocks[b].term;
    let mut changed = false;
    for k in 0..edges(term) {
        let to = edge(f, term, k).id as usize;
        changed |= stored & !t.stored[to] != 0;
        t.stored[to] |= stored;
    }
    changed
}

/// Returns whether some block gained. After the first pass, a block that gained nothing stays.
fn spread(
    f: &Func,
    a: &Analyses,
    t: &mut Tables,
    waits: &mut Rows,
    start: u32,
    is_first: bool,
) -> bool
    requires { Good f.now }
{
    let mut changed = false;
    for i in 0..a.graph.norder.min(BLOCKS) {
        let b = a.graph.order[i].id as usize;
        if b < f.nblocks && (is_first || t.stored[b] != t.entry[b]) {
            t.entry[b] = t.stored[b];
            let stored = on_through(f, t, waits, start, b);
            changed |= hand_on(f, t, b, stored);
        }
    }
    changed
}

/// A store of a word that may hold anything waits while an earlier store to its place is there,
/// with no call between: a later walk may take away the loads that keep that one.
pub fn mark_waiting(f: &Func, a: &Analyses, t: &mut Tables, waits: &mut Rows, start: u32)
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        t.stored[b] = 0;
    }
    for pass in 0..MAX_PASSES {
        if !spread(f, a, t, waits, start, pass == 0) {
            return;
        }
    }
}

fn has_copy(f: &Func, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let (first, end) = rows_of(f, b);
    for row in first..end {
        let inst = f.insts[row];
        if let Inst::Copy { .. } = inst {
            return true;
        }
    }
    false
}

/// Marks the head of each loop that holds another loop or a copy.
fn mark_hopeful(f: &Func, a: &Analyses, t: &mut Tables)
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        t.stored[b] = 0;
    }
    for k in 0..a.graph.norder.min(BLOCKS) {
        let block = a.graph.order[k];
        let b = block.id as usize;
        if b >= f.nblocks {
            continue;
        }
        if let (true, Within::Loop { head }) = (a.loops.is_head[b], a.loops.parent_loop[b]) {
            t.stored[head.id as usize % BLOCKS] = 1;
        }
        if let (true, Within::Loop { head }) = (has_copy(f, b), a.loops.innermost(block)) {
            t.stored[head.id as usize % BLOCKS] = 1;
        }
    }
}

/// No store waits in a loop that holds neither a loop nor a copy: nothing later takes away a load
/// there.
pub fn release_inner(f: &Func, a: &Analyses, t: &mut Tables, waits: &mut Rows)
    requires { Good f.now }
{
    mark_hopeful(f, a, t);
    for k in 0..a.graph.norder.min(BLOCKS) {
        let block = a.graph.order[k];
        if block.id as usize >= f.nblocks {
            continue;
        }
        let Within::Loop { head } = a.loops.innermost(block) else {
            continue;
        };
        if t.stored[head.id as usize % BLOCKS] == 0 {
            let (first, end) = rows_of(f, block.id as usize);
            for row in first..end {
                waits[row] = false;
            }
        }
    }
}
