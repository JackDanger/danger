// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that sit in like halves of two registers, as one field of two items does.

use crate::edit;
use crate::edit::Written;
use crate::mates::{Seat, Tables, line, next_line};
use mid::{Func, Reg};

/// How far the line that writes the other half may stand.
const NEAR: u32 = 16;

impl Tables {
    /// Whether the words are the same halves of two registers.
    pub fn are_across(&self, a: Reg, b: Reg) -> bool {
        match (self.seat(a), self.seat(b)) {
            (Seat::Low { low }, Seat::Low { low: other }) => low.id != other.id,
            (Seat::High { low }, Seat::High { low: other }) => low.id != other.id,
            _ => false,
        }
    }

    /// The word after which both halves of the register of `r`, which the row writes, are written.
    pub fn pair_end(&self, f: &Func, row: u32, r: Reg) -> Reg {
        let next = line(
            f,
            next_line(f, row.saturating_add(1), row.saturating_add(NEAR)),
        );
        match (self.seat(r), edit::written_by(&next)) {
            (Seat::Low { .. }, Written::One { dst }) if self.are_mates(r, dst) => dst,
            _ => r,
        }
    }
}
