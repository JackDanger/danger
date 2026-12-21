// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines that take a number out of a word of lanes.

use crate::mates::Tables;
use crate::mates::kinds::is_float;
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::reg;

impl Tables {
    /// A number is taken from either half of a register at the same cost.
    pub fn note_taken(&mut self, f: &Func, inst: Inst) -> bool {
        let word = match inst {
            Inst::Zext { src, .. } => src,
            Inst::Bin {
                op: BinOp::Shr,
                lhs: Operand::Reg { reg },
                rhs: Operand::Imm { .. },
                ..
            } => reg,
            _ => return false,
        };
        if !is_float(f, word) {
            return false;
        }
        self.set_leaving(reg(word));
        self.set_mixed(reg(word));
        true
    }
}
