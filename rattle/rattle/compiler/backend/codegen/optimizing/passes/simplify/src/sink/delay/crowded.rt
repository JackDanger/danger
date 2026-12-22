// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In a long block with more values than registers, a line that makes a new value of an old one
//! waits for its first reader. The old value is likely in the frame already, and the new one then
//! never goes there. So does a line whose operands the block reads later anyway.

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Sinking use AreRegisters };

use super::Tables;
use super::rows::{read_by_end, read_by_row, written, written_by_row};
use crate::motion::hoist::may_run_early;
use crate::sink::{is_half, is_load};
use ids::Class;
use mid::{Func, REGS};
use mid_func::regs::Regs;

/// A block of fewer rows is left alone. This is a guess, as are the next four.
const LONG: u32 = 20;

/// A value that nothing names for this many rows is likely to leave its register.
const FAR: u32 = 32;

/// How many words have to be live.
const CROWD: u32 = 18;

/// The same for a line that ends no value, which gains by any wait.
const FEW: u32 = 8;

/// A line may hold on to another operand if the block reads that one this often.
const SHARED: u8 = 4;

/// The most lines that wait together, each the only reader of the one before.
const MAX_CHAIN: u32 = 8;

/// What the block does with a register.
#[derive(Clone, Copy)]
pub struct Note {
    written_at: Option<u32>,
    reads: u8,
    /// The next row below the walk that reads it.
    next_read: Option<u32>,
    /// Its only reader, which waits if its writer does.
    follower: Option<u32>,
}

const BLANK: Note = Note {
    written_at: None,
    reads: 0,
    next_read: None,
    follower: None,
};

/// What a row reads.
#[derive(Clone, Copy)]
struct Operands {
    /// Those that it reads last, and one of them.
    dying: u32,
    last: usize,
    is_old: bool,
    kept: u32,
    may_be_held: bool,
}

pub fn is_long(f: &Func, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    f.blocks[b].insts.len >= LONG
}

impl Tables {
    fn forget(&mut self, list: &Regs)
        requires { AreRegisters list.now }
    {
        for j in 0..list.len {
            self.notes[list.regs[j].id as usize] = BLANK;
        }
    }

    fn note_row(&mut self, f: &Func, row: u32, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (row < f.now.ninsts) }
        ensures { Room_ list.new }
    {
        read_by_row(f, row as usize, list);
        'reads: for j in 0..list.len {
            let note = &mut self.notes[list.regs[j].id as usize];
            note.reads = note.reads.saturating_add(1);
        }
        written_by_row(f, row as usize, list);
        'writes: for j in 0..list.len {
            self.notes[list.regs[j].id as usize].written_at = Some(row);
        }
    }

    fn note_rows(&mut self, f: &Func, b: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        let insts = f.blocks[b].insts;
        read_by_end(f, b, list);
        self.forget(list);
        'clear: for row in insts.first..insts.first + insts.len {
            read_by_row(f, row as usize, list);
            self.forget(list);
            written_by_row(f, row as usize, list);
            self.forget(list);
        }
        'note: for row in insts.first..insts.first + insts.len {
            self.note_row(f, row, list);
        }
    }

    /// Notes that the row reads these registers.
    fn take_reads(&mut self, f: &Func, row: u32, list: &Regs) -> Operands
        requires { AreRegisters list.now }
        ensures { result.last < REGS }
    {
        let mut found = Operands {
            dying: 0,
            last: 0,
            is_old: false,
            kept: 0,
            may_be_held: true,
        };
        for j in 0..list.len {
            let r = list.regs[j].id as usize;
            let note = self.notes[r];
            found.may_be_held &= self.writers[r] <= 1 && matches!(f.classes[r], Class::Int);
            if note.next_read.is_some() {
                found.kept = found.kept.saturating_add(1);
                found.may_be_held &= note.reads >= SHARED;
            } else if matches!(f.classes[r], Class::Int) {
                found.dying = found.dying.saturating_add(1);
                found.last = r;
                found.is_old =
                    !matches!(note.written_at, Some(at) if row.saturating_sub(at) <= FAR);
            }
            self.notes[r].next_read = Some(row);
        }
        found
    }

    /// Whether the word that the row makes lies idle among many, or goes to a line whose word does.
    fn is_early(&self, row: u32, dst: usize, live: u32) -> bool
        requires { dst < REGS }
    {
        let note = self.notes[dst];
        let is_idle = matches!(note.next_read, Some(next) if next.saturating_sub(row) > FAR);
        (is_idle && live >= CROWD) || note.follower.is_some()
    }

    /// The same among fewer, and for a wait of any length.
    fn has_gap(&self, row: u32, dst: usize, live: u32) -> bool
        requires { dst < REGS }
    {
        let note = self.notes[dst];
        let is_next = matches!(note.next_read, Some(next) if next.saturating_sub(row) == 1);
        (!is_next && live >= FEW) || note.follower.is_some()
    }

    fn may_wait_inside(&self, f: &Func, row: u32, dst: usize) -> bool
        requires { Good f.now × (row < f.now.ninsts) × (dst < REGS) }
    {
        let inst = &f.insts[row as usize];
        self.writers[dst] == 1
            && !self.is_given[dst]
            && !self.may_wait[row as usize]
            && may_run_early(inst)
            && !is_load(inst)
            && !is_half(f, row as usize)
    }

    /// Marks the row and those that follow it.
    fn wait_inside(&mut self, f: &Func, row: u32)
        requires { Good f.now }
    {
        let mut at = row as usize;
        for counter in 0..MAX_CHAIN {
            if at >= f.ninsts {
                return;
            }
            self.may_wait[at] = true;
            self.waits_inside[at] = true;
            let Some(follower) = written(f, at).and_then(|dst| self.notes[dst % REGS].follower)
            else {
                return;
            };
            at = follower as usize;
        }
    }

    /// Returns how many words are live above the row.
    fn mark_crowded_row(&mut self, f: &Func, row: u32, below: u32, list: &mut Regs) -> u32
        requires { Good f.now × Room_ list.old × (row < f.now.ninsts) }
        ensures { Room_ list.new }
    {
        let (mut live, mut is_early, mut gains) = (below, false, false);
        if let Some(dst) = written(f, row as usize)
            && matches!(f.classes[dst], Class::Int)
            && self.notes[dst].next_read.is_some()
        {
            live = live.saturating_sub(1);
            let may_wait = self.may_wait_inside(f, row, dst);
            is_early = may_wait && self.is_early(row, dst, live);
            gains = may_wait && self.has_gap(row, dst, live);
        }
        read_by_row(f, row as usize, list);
        let operands = self.take_reads(f, row, list);
        let is_sole = operands.dying == 1 && self.notes[operands.last].reads == 1;
        if gains && operands.may_be_held && operands.dying == 0 {
            self.wait_inside(f, row);
        } else if gains
            && operands.may_be_held
            && is_sole
            && !operands.is_old
            && operands.kept <= 1
        {
            self.notes[operands.last].follower = Some(row);
        } else if is_early && operands.may_be_held && operands.dying == 1 {
            if operands.is_old && operands.kept <= 1 {
                self.wait_inside(f, row);
            } else if operands.kept == 0 && is_sole {
                self.notes[operands.last].follower = Some(row);
            }
        }
        live.saturating_add(operands.dying)
    }

    /// From the last row up. It counts only the words that the block reads.
    pub(super) fn mark_crowded(&mut self, f: &Func, b: usize, list: &mut Regs)
        requires { Good f.now × Room_ list.old × (b < f.now.nblocks) }
        ensures { Room_ list.new }
    {
        self.note_rows(f, b, list);
        let insts = f.blocks[b].insts;
        let mut row = insts.first + insts.len;
        read_by_end(f, b, list);
        let mut live = self.take_reads(f, row, list).dying;
        while row > insts.first {
            row -= 1;
            live = self.mark_crowded_row(f, row, live, list);
        }
    }
}
