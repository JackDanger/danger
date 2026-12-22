// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums of doubles that a loop carries side by side, each taking a product or a load of its own.

use crate::sink::packs::search::{follows, operand};
use crate::sink::packs::{LANES, NONE, Tables, WINDOW};
use machine::Float;
use mid::{Addr, Func, Inst, Operand};
use mid_func::operand::same;

/// How many lines lie at most between a sum and the load that tells its place, or its start.
const MOST_STEPS: u32 = 4;

impl Tables {
    /// The carried double that the line adds to, and after how many earlier lines.
    fn carried_root(&self, f: &Func, tail: usize, inst: Inst) -> Option<(Operand, u32)> {
        let mut line = inst;
        for steps in 0..MOST_STEPS {
            let Inst::FloatBin { f: Float::F64, .. } = line else {
                return None;
            };
            if self.is_carried(f, tail, operand(line, 0)) {
                return Some((operand(line, 0), steps));
            }
            let from = self.writer(operand(line, 0));
            if from == NONE {
                return None;
            }
            line = self.line(f, from as usize);
        }
        None
    }

    pub fn goes_round(&self, f: &Func, tail: usize, inst: Inst) -> bool {
        self.carried_root(f, tail, inst).is_some()
    }

    /// Whether one chain of sums round the loop takes the words of the first two lines in turn.
    pub fn is_added_up(&self, f: &Func, lines: [u16; LANES]) -> bool {
        let tail = self.last_moves(f);
        for at in 0..tail {
            let sum = self.line(f, at);
            let before = self.writer(operand(sum, 0));
            if self.writer(operand(sum, 1)) == lines[1]
                && before != NONE
                && self.writer(operand(self.line(f, before as usize), 1)) == lines[0]
            {
                return self.goes_round(f, tail, sum);
            }
        }
        false
    }

    /// Where the load lies that the line's new operand starts from, if the line adds to a carried
    /// double.
    fn sum_from(&self, f: &Func, tail: usize, at: usize) -> Option<Addr> {
        let inst = self.line(f, at);
        if self.pack_of[at % WINDOW] != NONE {
            return None;
        }
        self.carried_root(f, tail, inst)?;
        let mut from = self.writer(operand(inst, 1));
        for counter in 0..MOST_STEPS {
            if from == NONE {
                return None;
            }
            match self.line(f, from as usize) {
                Inst::Load { addr, .. } => return Some(addr),
                other => from = self.writer(operand(other, 0)),
            }
        }
        None
    }

    /// Whether the line adds to another double than each of the lines does, as far along its chain.
    /// Else the words would change places on the way round.
    fn adds_apart(&self, f: &Func, tail: usize, lines: &[u16; LANES], at: usize) -> bool {
        let Some((own, steps)) = self.carried_root(f, tail, self.line(f, at)) else {
            return false;
        };
        for k in 0..LANES {
            if lines[k] != NONE
                && let Some(other) = self.carried_root(f, tail, self.line(f, lines[k] as usize))
                && (same(own, other.0) || steps != other.1)
            {
                return false;
            }
        }
        true
    }

    fn next_sum(&self, f: &Func, tail: usize, addr: Addr) -> Option<(u16, Addr)> {
        for at in 0..tail {
            if let Some(next) = self.sum_from(f, tail, at)
                && follows(addr, next)
            {
                return Some(((at % WINDOW) as u16, next));
            }
        }
        None
    }

    /// Lists the sum at `at` and those that take the next words, and says how many: four or fewer
    /// than three.
    pub fn sums_from(&self, f: &Func, tail: usize, at: usize, lines: &mut [u16; LANES]) -> u8 {
        let Some(mut addr) = self.sum_from(f, tail, at) else {
            return 0;
        };
        let mut len = 1u8;
        lines[0] = (at % WINDOW) as u16;
        for k in 1..LANES {
            let Some((line, next)) = self.next_sum(f, tail, addr) else {
                break;
            };
            if !self.adds_apart(f, tail, lines, line as usize) {
                break;
            }
            lines[k] = line;
            (addr, len) = (next, k as u8 + 1);
        }
        if len == 3 {
            lines[2] = NONE;
            len = 2;
        }
        len
    }
}
