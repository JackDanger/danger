// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops a store or copy into the area whose words are written again, on every way on, before
//! anything can read them. A search proposes the words that are dead after each row, and a check
//! reads each row against its neighbors.

mod search;

ghost { from Rattle.mid.specs.Grown use block_row };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost {
  from Rattle.simplify.specs.Checks.Forgetting use
    AllHold, Among, BlockHolds, EndHolds, Goes, IsCovered, IsDead, IsSpan, RowHolds, Stays
};
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from RattleLanguage.Bits use bit_at as bit };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, Term};
use mid_func::regs::{edge, edges};
pub use search::release_inner;
use support::word;

/// How many words are looked at together, and their bytes.
const WORDS: u64 = 64;

const BYTES: u64 = 8 * WORDS;

/// How many such parts of the area are looked at.
const MAX_PARTS: u32 = 4;

/// A set of words is a number with a bit for each.
#[derive(Drop)]
pub struct Tables {
    /// The words that are dead where a block starts, and after each row.
    pub entry: [u64; BLOCKS],
    pub after: [u64; INSTS],
    /// The rows that are to be dropped.
    pub gone: [bool; INSTS],
    /// The words that some way into a block has stored. Each search keeps what a block last saw in
    /// the other's table.
    pub stored: [u64; BLOCKS],
    /// What `was_swept` last counted.
    pub seen: u64,
}

/// How bytes of the area lie among the words from some start on.
#[derive(Clone, Copy)]
struct Span {
    /// The words of which they have some byte, and those of which they have all.
    touched: u64,
    covered: u64,
    /// None lies outside the words.
    is_inside: bool,
}

/// The first `n` words.
fn below(n: u64) -> u64
    ensures { (j : ℕ) → j < 64 → bit result j ≡ ltb j n }
{
    if n >= WORDS { u64::MAX } else { (1 << n) - 1 }
}

/// The `len` bytes at the address, if that is a known place in the area.
fn span(start: u32, addr: Addr, len: u32) -> Option<Span>
    ensures { IfSome result (IsSpan start addr len) }
{
    let (Base::Area, Index::None) = (addr.base, addr.index) else {
        return None;
    };
    if addr.disp < 0 {
        return None;
    }
    let first = addr.disp as u64;
    let end = first + len as u64;
    let from = first.saturating_sub(start as u64);
    let to = end.saturating_sub(start as u64);
    Some(Span {
        touched: below((to + 7) / 8) & !below(from / 8),
        covered: below(to / 8) & !below((from + 7) / 8),
        is_inside: (start as u64 <= first) & (to <= BYTES),
    })
}

fn is_among(some: u64, all: u64) -> bool
    ensures { T result → Among some all }
{
    some & !all == 0
}

fn lies_in(start: u32, addr: Addr, len: u32, dead: u64) -> bool
    ensures { T result → IsDead start addr len dead }
{
    match span(start, addr, len) {
        Some(it) => it.is_inside & is_among(it.touched, dead),
        None => false,
    }
}

/// Whether the line only writes words that are dead after it.
fn is_dropped(start: u32, inst: Inst, after: u64) -> bool
    ensures { T result → Goes start after inst }
{
    match inst {
        Inst::Store { w, addr, .. } => lies_in(start, addr, word::bytes(w), after),
        Inst::Copy { dst, len, .. } => lies_in(start, dst, len, after),
        _ => false,
    }
}

fn covered(start: u32, addr: Addr, len: u32) -> u64
    ensures { IsCovered start addr len result }
{
    match span(start, addr, len) {
        Some(it) => it.covered,
        None => 0,
    }
}

/// The words that are dead before a line that stays.
fn before(start: u32, inst: Inst, after: u64) -> u64
    ensures { Stays start result after inst }
{
    match inst {
        Inst::Load { w, addr, .. } => match span(start, addr, word::bytes(w)) {
            Some(read) => after & !read.touched,
            None => 0,
        },
        Inst::Store { w, addr, .. } => after | covered(start, addr, word::bytes(w)),
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        } => {
            let written = covered(start, dst, len);
            match span(start, src, len) {
                Some(read) => (after | written) & !read.touched,
                None if apart => written,
                None => 0,
            }
        }
        Inst::Bulk { .. } | Inst::Call { .. } => 0,
        _ => after,
    }
}

/// The words that are dead wherever the block's end goes.
fn onward(f: &Func, t: &Tables, b: usize) -> u64
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { (start : ℕ) → EndHolds f.now t.now start (block_row f.now b).term result }
{
    let term = &f.blocks[b].term;
    if let Term::Return { .. } = *term {
        return 0;
    }
    let mut dead = u64::MAX;
    for k in 0..edges(term) {
        dead &= t.entry[edge(f, term, k).id as usize];
    }
    dead
}

fn row_holds(f: &Func, t: &Tables, start: u32, dead: u64, row: usize) -> bool
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { T result → RowHolds f.now t.now start dead row }
{
    let (inst, after) = (f.insts[row], t.after[row]);
    if t.gone[row] {
        is_dropped(start, inst, after) & is_among(dead, after)
    } else {
        is_among(dead, before(start, inst, after))
    }
}

fn block_holds(f: &Func, t: &Tables, start: u32, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { T result → BlockHolds f.now t.now start b }
{
    let insts = f.blocks[b].insts;
    let mut dead = t.entry[b];
    for row in insts.first as usize..insts.first as usize + insts.len as usize {
        if !row_holds(f, t, start, dead, row) {
            return false;
        }
        dead = t.after[row];
    }
    is_among(dead, onward(f, t, b))
}

fn holds(f: &Func, t: &Tables, start: u32) -> bool
    requires { Good f.now }
    ensures { T result → AllHold f.now t.now start f.now.nblocks }
{
    for b in 0..f.nblocks {
        if !block_holds(f, t, start, b) {
            return false;
        }
    }
    true
}

fn drop_if_checked(f: &mut Func, t: &Tables, start: u32)
    requires { Good f.old }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new }
{
    if !holds(f, t, start) {
        return;
    }
    for row in 0..f.ninsts {
        if t.gone[row] {
            f.insts[row] = Inst::Nop;
        }
    }
}

/// Looks at the parts of the area to which a word that may hold anything is stored. With
/// `is_patient`, marks the stores of such words that are to stay for now.
pub fn sweep(
    f: &mut Func,
    a: &Analyses,
    t: &mut Tables,
    waits: &mut [bool; INSTS],
    is_patient: bool,
)
    requires { Good f.old }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new }
{
    let mut from = 0;
    for counter in 0..MAX_PARTS {
        let Some(start) = search::next_part(f, from) else {
            return;
        };
        if search::propose(f, a, t, start) {
            drop_if_checked(f, t, start);
        }
        if is_patient {
            search::mark_waiting(f, a, t, waits, start);
        }
        from = start.saturating_add(BYTES as u32);
    }
}

/// Whether the function has as many copies and lines that name the area as when this last asked.
pub fn was_swept(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
{
    let mut count = 1u64;
    for row in 0..f.ninsts {
        let touches = match f.insts[row] {
            Inst::Load { addr, .. } | Inst::Store { addr, .. } | Inst::Lea { addr, .. } => {
                matches!(addr.base, Base::Area)
            }
            Inst::Copy { .. } => true,
            _ => false,
        };
        count = count.wrapping_add(touches as u64);
    }
    let same = count == t.seen;
    t.seen = count;
    same
}
