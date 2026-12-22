// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs of stores of one number, which take it from both halves of a vector register.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::mates::copied::Place;
use crate::mates::joints::{Joint, joint_of};
use crate::mates::{Seat, Source, Tables, line, next_line};
use ids::Run;
use machine::Width;
use mid::{Func, Inst, Operand, Reg};
use mid_func::operand;

/// The table is read at each store of a number, so it is small.
const MAX_FILLS: usize = 64;

/// The fewest pairs of stores of 0 that pay for the register, and of another number.
const MIN_ZEROS: u32 = 1;

const MIN_OTHERS: u32 = 4;

/// The rows from `first` up to `end` store one number, which the halves of `low` hold.
#[derive(Clone, Copy)]
pub struct Fill {
    pub first: u32,
    pub end: u32,
    pub low: Reg,
}

#[derive(Drop)]
pub struct Fills {
    pub runs: [Fill; MAX_FILLS],
    pub len: usize,
    pub calls_in_loop: bool,
}

impl Fills {
    fn push(&mut self, run: Fill) {
        if self.len < MAX_FILLS {
            self.runs[self.len] = run;
            self.len += 1;
        }
    }

    /// The run that holds the row.
    pub fn at(&self, row: u32) -> Option<Fill> {
        for k in 0..MAX_FILLS {
            if k >= self.len {
                return None;
            }
            let run = self.runs[k];
            if run.first <= row && row < run.end {
                return Some(run);
            }
        }
        None
    }

    pub fn starts_at(&self, row: u32) -> bool {
        match self.at(row) {
            Some(run) => run.first == row,
            None => false,
        }
    }
}

/// The number that the line stores as a word.
fn number(inst: Inst) -> Option<u64> {
    match inst {
        Inst::Store {
            w: Width::W64,
            src: Operand::Imm { bits },
            ..
        } => Some(bits),
        _ => None,
    }
}

/// The fewest pairs of stores of `bits` that make a run.
fn least_pairs(bits: u64) -> u32 {
    if bits == 0 { MIN_ZEROS } else { MIN_OTHERS }
}

/// Whether the two rows store `bits` side by side.
fn fill_both(f: &Func, row: u32, next: u32, bits: u64) -> bool {
    let (first, second) = (line(f, row), line(f, next));
    let Joint::Stores = joint_of(first, second) else {
        return false;
    };
    number(first) == Some(bits) && number(second) == Some(bits)
}

/// Whether the row and the next store one register side by side.
fn repeats(f: &Func, row: u32) -> bool {
    let (first, second) = (line(f, row), line(f, row.saturating_add(1)));
    match (joint_of(first, second), first, second) {
        (Joint::Stores, Inst::Store { src, .. }, Inst::Store { src: other, .. }) => {
            !operand::is_imm(src) && operand::same(src, other)
        }
        _ => false,
    }
}

/// Whether four rows of the block do.
pub fn fills_four(f: &Func, rows: Run, row: u32) -> bool {
    let end = rows.first.saturating_add(rows.len);
    row.saturating_add(4) <= end && (0..3).all(|k| repeats(f, row.saturating_add(k)))
}

impl Tables {
    /// Rows fill words with one that may lie in a general register. No call keeps a vector register.
    pub fn want_kept(&mut self, f: &Func, at: Place, row: u32) {
        let Inst::Store {
            src: Operand::Reg { reg: x },
            ..
        } = line(f, row)
        else {
            return;
        };
        let is_own = matches!(self.seat(x), Seat::Own);
        let is_kept = is_own && self.word(x).depth <= at.depth && self.has_room();
        let from = match self.word(x).source {
            Source::Row { row, .. } => row,
            _ => 0,
        };
        let calls = |other: u32| matches!(line(f, other), Inst::Call { .. });
        if !is_kept
            || (at.depth > 0 && self.fills.calls_in_loop)
            || !fills_four(f, at.rows, row)
            || !self.has_scans()
        {
            return;
        }
        self.scans = self.scans.saturating_add(1);
        if !(from..row).any(calls) {
            let low = self.new_pair();
            self.set_seat(x, Seat::Both { low });
        }
    }

    /// Notes the run that starts at `first` if it is long enough, and returns the row after it.
    fn take_fill(&mut self, f: &Func, first: u32, end: u32, bits: u64) -> u32 {
        let mut row = first;
        let mut pairs: u32 = 0;
        while row < end {
            let next = next_line(f, row + 1, end);
            if next >= end || !fill_both(f, row, next, bits) {
                break;
            }
            pairs = pairs.saturating_add(1);
            row = next_line(f, next + 1, end);
        }
        // One more store of the number is shorter from the register.
        if pairs > 0 && row < end && number(line(f, row)) == Some(bits) {
            row += 1;
        }
        if pairs >= least_pairs(bits) && self.fills.len < MAX_FILLS && self.has_room() {
            let low = self.new_pair();
            self.fills.push(Fill {
                first,
                end: row,
                low,
            });
        }
        row
    }

    fn find_fills_in(&mut self, f: &Func, rows: Run)
        requires { Sized f.now × Within_ rows f.now.ninsts }
    {
        let end = rows.first + rows.len;
        let mut from = rows.first;
        for row in rows.first..end {
            if row >= from {
                if let Some(bits) = number(line(f, row)) {
                    from = self.take_fill(f, row, end, bits);
                }
            }
        }
    }

    /// Gives each run its register, and says whether there is one.
    pub fn find_fills(&mut self, f: &Func) -> bool
        requires { Good f.now }
    {
        self.fills.len = 0;
        for b in 0..f.nblocks {
            self.find_fills_in(f, f.blocks[b].insts);
        }
        self.fills.len > 0
    }
}
