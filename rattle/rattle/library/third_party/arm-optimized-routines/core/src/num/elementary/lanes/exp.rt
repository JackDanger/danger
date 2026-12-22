// Double-precision 2^x function.
//
// Copyright (c) 2018, Arm Limited.
// SPDX-License-Identifier: MIT
//
//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The main paths of `../exp.rt`, on four lanes.

use super::four::{Reals, Words, reals};
use crate::num::elementary::common::{WHOLE, WHOLE_128THS};
use crate::num::elementary::exp::{
    FIFTH, FOURTH, LEAST_SQUARE, PER_STEP, SECOND, STEP_BACK, STEP_BACK_LOW, THIRD,
};
use crate::num::elementary::tables::exp::row;

ghost {
  from Rattle.core.specs.Numbers.Elementary.Models.Four use Computes, Each, Passes, real, word
};

#[inline(always)]
fn power(steps: Words) -> (Reals, Reals)
    ensures { Each λ i. (real result.0.lanes i, real result.1.lanes i) ≡ specs.exp_model.power (word steps.lanes i) }
{
    let (a, b, c, d) = steps.parts();
    let (a, b, c, d) = (row(a), row(b), row(c), row(d));
    (
        Reals::from_bits(Words::of(a.0, b.0, c.0, d.0) + (steps << 45)),
        Reals::of(a.1, b.1, c.1, d.1),
    )
}

#[inline(always)]
pub(super) fn exp_range(x: Reals) -> u64
    ensures { Passes specs.four.exp_range x.lanes result }
{
    x.abs().where_below(reals(700.0))
}

#[inline(always)]
pub(super) fn exp(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.exp_range specs.exp_model.exp64 x.lanes result.0.lanes result.1 }
{
    let shifted = x.linear(PER_STEP, WHOLE);
    let (start, offset) = power(shifted.to_bits());
    let count = shifted - reals(WHOLE);
    let rough = count.mul_add(reals(STEP_BACK), x);
    let r = count.mul_add(reals(STEP_BACK_LOW), rough);

    let (lower, upper) = (rough.linear(THIRD, SECOND), rough.linear(FIFTH, FOURTH));
    let least = reals(LEAST_SQUARE);
    let curve = rough.mul_add(rough, least).mul_add(upper, lower);
    let growth = r.mul_add(r, least).mul_add(curve, r + offset);
    (start.mul_add(growth, start), 0b1111)
}

#[inline(always)]
pub(super) fn exp2_range(x: Reals) -> u64
    ensures { Passes specs.four.exp2_range x.lanes result }
{
    x.abs().where_below(reals(1000.0))
}

#[inline(always)]
pub(super) fn exp2(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.exp2_range specs.exp_model.exp2 x.lanes result.0.lanes result.1 }
{
    let shift = reals(WHOLE_128THS);
    let shifted = x + shift;
    let (start, offset) = power(shifted.to_bits());
    let r = x - (shifted - shift);

    let square = r.mul_add(r, reals(LEAST_SQUARE));
    let lower = r.linear(0.055504108664819425, 0.24022650695908526);
    let upper = r.linear(0.0013333561855883064, 0.009618132380150373);
    let growth = square.mul_add(
        square.mul_add(upper, lower),
        r.mul_add(reals(0.6931471805599453), offset),
    );
    (start.mul_add(growth, start), 0b1111)
}
