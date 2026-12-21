// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two neighboring lines on lanes.

use crate::mates::Tables;
use crate::mates::joints::Joint;
use crate::mates::kinds::counts_once;
use mid::{Func, Inst};
use mid_func::operand;

impl Tables {
    /// Seats what two lines of lanes read and write. Returns whether they go together.
    pub(super) fn pair_lanes(&mut self, f: &Func, how: Joint, first: Inst, second: Inst) -> bool {
        let Inst::Lanes {
            op,
            dst,
            lhs,
            rhs,
            ..
        } = first
        else {
            return false;
        };
        let Inst::Lanes {
            dst: high,
            lhs: a,
            rhs: b,
            ..
        } = second
        else {
            return false;
        };
        let written = operand::reg(dst);
        let reads_first = operand::same(a, written) || operand::same(b, written);
        if reads_first || !self.may_take(f, op, dst) || !self.may_take(f, op, high) {
            return false;
        }
        match how {
            Joint::Wordwise => {
                let left = self.may_meet(lhs, a) || self.straddle(f, lhs, a);
                if !left || !(self.may_meet(rhs, b) || self.straddle(f, rhs, b)) {
                    return false;
                }
                self.want_either(f, lhs, a);
                if !counts_once(op) {
                    self.want_either(f, rhs, b);
                }
            }
            Joint::Lookups { high } => {
                let (low, above) = if high { (a, lhs) } else { (lhs, a) };
                self.want(f, low, above);
                self.want(f, rhs, b);
            }
            // A rotation reads the first word again after the second.
            Joint::Slides => {
                if self.is_high(rhs) || operand::same(lhs, b) {
                    self.want(f, lhs, rhs);
                } else {
                    self.want(f, rhs, b);
                    self.want_below(f, lhs, rhs);
                }
            }
            Joint::Packs => {
                self.want_sides(f, first);
                self.want_sides(f, second);
            }
            _ => {
                if self.is_high(lhs) || self.is_high(rhs) {
                    self.want(f, lhs, lhs);
                    self.want(f, rhs, rhs);
                }
            }
        }
        self.join(dst, high);
        true
    }
}
