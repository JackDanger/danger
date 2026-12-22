// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that a line reads from the high half of one register and the low half of the next.

use crate::mates::kinds::is_float;
use crate::mates::{Seat, Source, Tables};
use mid::{Func, Operand, Reg};

impl Tables {
    /// Whether the words are, or `want_below` may make them, the high half of one register and the
    /// low half of another.
    pub fn straddle(&self, f: &Func, a: Operand, b: Operand) -> bool {
        let Operand::Reg { reg: x } = a else {
            return false;
        };
        let Operand::Reg { reg: y } = b else {
            return false;
        };
        let Seat::Low { .. } = self.seat(y) else {
            return false;
        };
        if let Source::Phi { phi, .. } = self.word(x).source {
            if self.may_move(f, x) && self.may_move(f, phi) {
                return true;
            }
        }
        self.is_high(a) || self.is_kept(f, x, y)
    }

    /// Whether a loop that writes `y` keeps `x`, which may then be copied to both halves.
    fn is_kept(&self, f: &Func, x: Reg, y: Reg) -> bool {
        self.stays(x) && is_float(f, x) && self.word(x).depth < self.word(y).depth
    }

    /// `a` is read from a high half, and `b` from the low half above it.
    pub fn want_below(&mut self, f: &Func, a: Operand, b: Operand) {
        self.want_high(f, a);
        if let Operand::Reg { reg: x } = a {
            if let Operand::Reg { reg: y } = b {
                if self.is_kept(f, x, y) {
                    self.want(f, a, a);
                }
            }
        }
    }

    /// The two words are read together, from one register or from two neighbors.
    pub fn want_either(&mut self, f: &Func, a: Operand, b: Operand) {
        if self.straddle(f, a, b) {
            self.want_below(f, a, b);
        } else {
            self.want(f, a, b);
        }
    }
}
