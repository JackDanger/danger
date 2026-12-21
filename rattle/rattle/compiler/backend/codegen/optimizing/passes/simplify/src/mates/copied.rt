// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that go from one place in memory to another, side by side, and are read by nothing else.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::mates::joints::{Joint, joint_of};
use crate::mates::kinds::is_float;
use crate::mates::{Seat, Source, Tables, line, next_line, reaches};
use ids::Run;
use mid::{Addr, Base, Func, Index, Inst, Operand, REGS, Reg};
use mid_flow::loops::Loops;
use mid_func::operand;
use mid_func::regs::Regs;

/// The most pairs for which the stores of the whole function are read.
const MAX_SCANS: u32 = 256;

/// A block's rows, and how many loops are round it.
#[derive(Clone, Copy)]
pub struct Place {
    pub rows: Run,
    pub depth: u8,
}

fn stores_at(inst: Inst, from: Addr, lo: i64, hi: i64) -> bool {
    let Inst::Store { addr, .. } = inst else {
        return false;
    };
    let off = addr.disp as i64 - from.disp as i64;
    operand::same_start(addr, from) && lo <= off && off < hi
}

/// Whether the line copies over both words at `from`.
fn copies_over(inst: Inst, from: Addr) -> bool {
    let Inst::Copy { dst, len, .. } = inst else {
        return false;
    };
    let off = from.disp as i64 - dst.disp as i64;
    operand::same_start(dst, from) && 0 <= off && off % 16 == 0 && off + 16 <= len as i64
}

/// More words than this would not fit the registers one by one.
const MAX_FRESH: u32 = 4;

/// The loads in some rows from addresses that start alike.
#[derive(Clone, Copy)]
struct Loads {
    count: u32,
    /// One comes soon after a call.
    follow_call: bool,
}

fn loads_from(f: &Func, rows: Run, from: Addr) -> Loads
    requires { Sized f.now × Within_ rows f.now.ninsts }
{
    let (mut count, mut follow_call, mut left) = (0u32, false, 0u32);
    for row in rows.first..rows.first + rows.len {
        match line(f, row) {
            Inst::Call { .. } => left = MAX_NEAR,
            Inst::Load { addr, .. } if operand::same_start(addr, from) => {
                count = count.saturating_add(1);
                follow_call |= left > 0;
            }
            Inst::Nop => {}
            _ => left = left.saturating_sub(1),
        }
    }
    Loads { count, follow_call }
}

/// How many rows on either side of a load are read for others like it.
const MAX_NEAR: u32 = 8;

/// The rows round one of them.
fn near(rows: Run, row: u32) -> Run
    requires { rows.first + rows.len < 2 ^ 32 }
    ensures { result.first + result.len ≤ rows.first + rows.len }
{
    let end = row.saturating_add(MAX_NEAR).min(rows.first + rows.len);
    let first = row.saturating_sub(MAX_NEAR).max(rows.first).min(end);
    let len = end - first;
    Run { first, len }
}

/// What a line stores, or 0 if it is no store.
fn stored(inst: Inst) -> Operand {
    match inst {
        Inst::Store { src, .. } => src,
        _ => operand::imm(0),
    }
}

impl Tables {
    fn note_pair(&mut self, first: Inst, second: Inst) {
        let Joint::Stores = joint_of(first, second) else {
            return;
        };
        let (Operand::Reg { reg: low }, Operand::Reg { reg: high }) = (
            stored(first),
            stored(second),
        ) else {
            return;
        };
        let word = &mut self.words[low.id as usize % REGS];
        let above = Some(high.id);
        if word.above.is_none() || word.above == above {
            word.above = above;
            word.pairs = word.pairs.saturating_add(1);
        }
    }

    /// Counts the neighboring lines that store two words side by side.
    pub fn note_pairs(&mut self, f: &Func, insts: Run)
        requires { Sized f.now × Within_ insts f.now.ninsts }
    {
        let end = insts.first + insts.len;
        for row in insts.first..end {
            if let Inst::Store { .. } = line(f, row) {
                let next = next_line(f, row + 1, end);
                if next < end {
                    self.note_pair(line(f, row), line(f, next));
                }
            }
        }
    }

    pub fn note_lent(&mut self, list: &Regs, depth: u8)
        requires { Room_ list.now }
    {
        for k in 0..list.len {
            let word = &mut self.words[list.regs[k].id as usize % REGS];
            if !reaches(word.lent_at, depth) {
                word.lent_at = Some(depth);
            }
        }
    }

    /// Whether a call in as many loops takes the address of a few words, or ends just before they
    /// are loaded. It may have stored them one by one, and a load of two would wait for that.
    fn may_be_fresh(&self, f: &Func, at: Place, from: Addr) -> bool
        requires { Sized f.now × Within_ at.rows f.now.ninsts }
    {
        let (Base::Reg { reg }, Index::None) = (from.base, from.index) else {
            return false;
        };
        let loads = loads_from(f, at.rows, from);
        let is_reached = loads.follow_call || reaches(self.word(reg).lent_at, at.depth);
        is_reached && loads.count <= MAX_FRESH
    }

    /// Whether the words begin a short value whose address the caller gave, as of an argument that
    /// it has just built.
    fn is_given(&self, f: &Func, at: Place, from: Addr) -> bool
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        let (Base::Reg { reg }, Index::None) = (from.base, from.index) else {
            return false;
        };
        let is_first = at.depth == 0 && 0 <= from.disp && from.disp <= 8;
        is_first
            && matches!(self.word(reg).source, Source::Param)
            && loads_from(f, at.rows, from).count <= MAX_FRESH
    }

    /// Whether a store of the word goes with no other. One number twice goes as one.
    fn goes_alone(&self, word: Operand, other: Operand) -> bool {
        match word {
            Operand::Imm { .. } => !operand::same(word, other),
            Operand::Reg { reg } => self.word(reg).is_plain,
        }
    }

    /// Whether the rows write one of the two words at `from` apart from the other.
    fn stores_part(&self, f: &Func, rows: Run, from: Addr) -> bool
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        let mut low = None;
        let mut high = None;
        for row in rows.first..rows.first + rows.len {
            let inst = line(f, row);
            if stores_at(inst, from, 0, 8) {
                low = Some(stored(inst));
            }
            if stores_at(inst, from, 8, 16) {
                high = Some(stored(inst));
            }
        }
        match (low, high) {
            (None, None) => false,
            (Some(a), Some(b)) => self.goes_alone(a, b) || self.goes_alone(b, a),
            _ => true,
        }
    }

    /// Whether a block in at least `depth` loops writes the two words apart at an address with no
    /// index. A load of both would wait for those stores to reach the cache.
    fn is_stored_in_part(&self, f: &Func, loops: &Loops, depth: u8, from: Addr) -> bool
        requires { Good f.now }
    {
        let Index::None = from.index else {
            return false;
        };
        for b in 0..f.nblocks {
            if depth <= loops.depth[b] && self.stores_part(f, f.blocks[b].insts, from) {
                return true;
            }
        }
        false
    }

    /// Whether the two words are only stored, by neighboring lines that go together.
    fn are_copied(&self, f: &Func, a: Reg, b: Reg) -> bool {
        let x = self.word(a);
        let y = self.word(b);
        if x.is_plain
            || y.is_plain
            || x.copied_at.is_some()
            || y.copied_at.is_some()
            || x.mixes > 0
            || y.mixes > 0
            || x.stores == 0
            || x.stores != y.stores
        {
            return false;
        }
        let in_order = x.above == Some(b.id) && x.pairs == x.stores;
        // A wide loop that turns words round stores them the other way.
        let turned = y.above == Some(a.id) && y.pairs == y.stores;
        in_order || (turned && is_float(f, a) && is_float(f, b))
    }

    /// Whether a line on lanes made the word, or it already sits below another.
    fn is_of_lanes(&self, f: &Func, word: Operand) -> bool {
        let Operand::Reg { reg } = word else {
            return false;
        };
        if let Seat::Low { .. } = self.seat(reg) {
            return true;
        }
        match self.word(reg).source {
            Source::Row { row, .. } => matches!(line(f, row), Inst::Lanes { .. }),
            _ => false,
        }
    }

    /// Whether some row stores there what a line on lanes made, as a rule with the next word.
    fn is_stored_from_lanes(&self, f: &Func, from: Addr) -> bool
        requires { Good f.now }
    {
        for row in 0..f.ninsts {
            let inst = f.insts[row];
            if stores_at(inst, from, 0, 1) && self.is_of_lanes(f, stored(inst)) {
                return true;
            }
            if copies_over(inst, from) {
                return true;
            }
        }
        false
    }

    /// Whether the words loaded from `from` are best copied as one.
    pub fn suit_copy(
        &mut self,
        f: &Func,
        loops: &Loops,
        at: Place,
        from: Addr,
        a: Reg,
        b: Reg,
    ) -> bool
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        self.are_copied(f, a, b)
            && !self.is_given(f, at, from)
            && self.suits_place(f, loops, at, from)
    }

    pub(super) fn has_scans(&self) -> bool {
        self.scans < MAX_SCANS
    }

    /// Whether a load of the two words at `from` need not wait for narrower stores.
    pub(super) fn suits_place(&mut self, f: &Func, loops: &Loops, at: Place, from: Addr) -> bool
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        let is_in_frame = matches!(from.base, Base::Area);
        if self.scans >= MAX_SCANS {
            return !is_in_frame;
        }
        self.scans += 1;
        // Other words of the frame were probably just stored, one by one.
        if is_in_frame && !self.is_stored_from_lanes(f, from) {
            return false;
        }
        if at.depth > 0 && self.stores_part(f, at.rows, from) {
            return false;
        }
        !self.may_be_fresh(f, at, from) && !self.is_stored_in_part(f, loops, at.depth, from)
    }

    /// Whether a row loads a word for lanes just below or above the two at `from`.
    fn has_neighbor(&self, f: &Func, rows: Run, from: Addr) -> bool
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        for row in rows.first..rows.first + rows.len {
            if let Inst::Load { dst, addr, .. } = line(f, row) {
                let off = addr.disp as i64 - from.disp as i64;
                let is_beside = operand::same_start(addr, from) && (off == -8 || off == 16);
                if is_beside && is_float(f, dst) && self.word(dst).is_lanes {
                    return true;
                }
            }
        }
        false
    }

    /// Whether two words for lanes are fields that a callee may have just stored one by one. A
    /// longer run of such words is a vector, as a rule.
    pub(super) fn may_wait(
        &mut self,
        f: &Func,
        loops: &Loops,
        at: Place,
        from: Addr,
        low: Reg,
    ) -> bool
        requires { Good f.now × Within_ at.rows f.now.ninsts }
    {
        let Source::Row { row, .. } = self.word(low).source else {
            return false;
        };
        let rows = near(at.rows, row);
        let is_in_frame = matches!((from.base, from.index), (Base::Area, Index::None));
        self.has_scans()
            && (is_in_frame || self.may_be_fresh(f, Place { rows, ..at }, from))
            && !self.has_neighbor(f, rows, from)
            && !self.suits_place(f, loops, at, from)
    }

    /// Whether the two lines load neighboring words that are only copied.
    fn load_copies(&self, f: &Func, first: Inst, second: Inst) -> bool {
        let Joint::Loads = joint_of(first, second) else {
            return false;
        };
        let Inst::Load { dst, .. } = first else {
            return false;
        };
        let Inst::Load { dst: high, .. } = second else {
            return false;
        };
        self.are_copied(f, dst, high)
    }

    /// Whether the rows hold neighboring loads of words that are only copied.
    pub fn has_copy(&self, f: &Func, insts: Run) -> bool
        requires { Sized f.now × Within_ insts f.now.ninsts }
    {
        let end = insts.first + insts.len;
        for row in insts.first..end {
            if let Inst::Load { .. } = line(f, row) {
                let next = next_line(f, row + 1, end);
                if next < end && self.load_copies(f, line(f, row), line(f, next)) {
                    return true;
                }
            }
        }
        false
    }
}
