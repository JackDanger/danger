// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes cut to half their width. A line reads the two words of one register, so these steps go
//! line by line until they pack.

ghost { from Rattle.expand.specs.Composed use Makes, Narrows };
ghost { from Rattle.mid.specs.Grown use Sized };

use crate::composed::steps::{Lines, Sides, both, hold};
use machine::Width;
use mid::{BinOp, Func, LaneOp, Operand, VectorOp};

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const PACK: LaneOp = LaneOp::Vector { op: VectorOp::Pack };

/// A lane that fits the width is packed as it is. `bits` has the low half of each wide lane.
pub fn write(out: &mut Func, lines: &Lines, bits: u64) -> Sides
    requires { Sized out.old × Narrows lines.now bits }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let (low, high, halves) = (lines.low, lines.high, lines.are_halves);
    let mask = hold(out, halves, bits);
    let first = both(out, halves, AND, Width::W64, sides(low.lhs, low.rhs), mask);
    let second = both(
        out,
        halves,
        AND,
        Width::W64,
        sides(high.lhs, high.rhs),
        mask,
    );
    let (lhs, rhs) = (sides(first.low, second.low), sides(first.high, second.high));
    both(out, halves, PACK, low.w, lhs, rhs)
}

fn sides(low: Operand, high: Operand) -> Sides
    ensures { result ≡ record { low = low; high = high } }
{
    Sides { low, high }
}
