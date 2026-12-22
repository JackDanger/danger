// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Packs that no store ends: from loads of neighboring words, on through the lines that use them.

use crate::sink::packs::search::{alike, operand};
use crate::sink::packs::{NONE, Tables, WINDOW, on_lanes};
use mid::{Func, Inst, LaneSet};
use mid_func::operand::same;

/// For each line, the one that does the same to the next word.
pub type Mates = [u16; WINDOW];

impl Tables {
    /// Whether operand `nth` of the two lines is one word, or two that stand side by side.
    fn rise_together(
        &self,
        f: &Func,
        set: &LaneSet,
        mates: &Mates,
        pair: (Inst, Inst),
        nth: usize,
    ) -> bool {
        let (a, b) = (operand(pair.0, nth), operand(pair.1, nth));
        let (low, high) = (self.writer(a), self.writer(b));
        if same(a, b) {
            return nth == 1 || !same(operand(pair.0, 1), operand(pair.1, 1));
        }
        if low == NONE || high == NONE {
            return false;
        }
        let made = self.line(f, low as usize);
        let is_load = matches!(made, Inst::Load { .. });
        mates[low as usize % WINDOW] == high
            || (is_load && alike(f, set, made, self.line(f, high as usize)))
    }

    fn mate_for(&self, f: &Func, set: &LaneSet, mates: &Mates, taken: &Mates, at: usize) -> u16 {
        let inst = self.line(f, at);
        for other in 0..self.len {
            let pair = (inst, self.line(f, other));
            if other != at
                && taken[other % WINDOW] == NONE
                && self.pack_of[other % WINDOW] == NONE
                && alike(f, set, pair.0, pair.1)
                && self.rise_together(f, set, mates, pair, 0)
                && self.rise_together(f, set, mates, pair, 1)
            {
                return (other % WINDOW) as u16;
            }
        }
        NONE
    }

    /// Leaves in `mates` the pairs whose words no other pair takes.
    pub fn find_mates(&self, f: &Func, set: &LaneSet, mates: &mut Mates) {
        let mut taken = [NONE; WINDOW];
        for at in 0..self.len {
            let is_free = taken[at % WINDOW] == NONE && self.pack_of[at % WINDOW] == NONE;
            if is_free && matches!(on_lanes(self.line(f, at)), Inst::Lanes { .. }) {
                let mate = self.mate_for(f, set, mates, &taken, at);
                if mate != NONE {
                    mates[at % WINDOW] = mate;
                    taken[at % WINDOW] = mate;
                    taken[mate as usize % WINDOW] = mate;
                }
            }
        }
        for at in 0..self.len {
            if taken[at % WINDOW] != NONE {
                for nth in 0..2 {
                    let from = self.writer(operand(self.line(f, at), nth));
                    if from != NONE {
                        mates[from as usize % WINDOW] = NONE;
                    }
                }
            }
        }
    }
}
