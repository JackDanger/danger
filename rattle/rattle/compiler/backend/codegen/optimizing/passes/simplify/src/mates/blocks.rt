// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two lines that give the words of one operation on numbers of 128 bits.

use crate::mates::Tables;
use mid::{Both, Func, Inst};
use mid_func::operand::reg;

impl Tables {
    pub fn note_both(&mut self, x: Both) {
        self.note_lanes(reg(x.low));
        self.note_lanes(reg(x.high));
    }

    fn want_both(&mut self, f: &Func, x: Both) {
        self.want(f, reg(x.low), reg(x.high));
    }

    pub fn pair_blocks(&mut self, f: &Func, first: Inst, second: Inst) -> bool {
        let Inst::Block { dst, a, b, c, .. } = first else {
            return false;
        };
        let Inst::Block { dst: high, .. } = second else {
            return false;
        };
        if !self.may_move(f, dst) || !self.may_move(f, high) {
            return false;
        }
        self.want_both(f, a);
        self.want_both(f, b);
        self.want_both(f, c);
        self.join(dst, high);
        true
    }
}
