//===-- Utilities for double-double data type. ------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// SPDX-License-Identifier: MIT
// origin: core-math/src/binary64/hypot/hypot.c
// Copyright (c) 2022 Alexei Sibidanov.
// Ported to Rust in 2025, TG
// Approximate CORE-MATH commit: 8ea8ea35c518
//
// Double-precision x^y function.
//
// Copyright (c) 2018, Arm Limited.
// SPDX-License-Identifier: MIT
// Modified by Anthropic, 2026-12-14

//! A float that is nearly always the nearest, with what it lacks.

use crate::num::elementary::double::{Double, to_bits};
use crate::num::elementary::exact::{Real, product, sum};
use crate::num::elementary::exp::{FIFTH, FOURTH, SECOND, STEP_BACK_LOW, Steps, THIRD, steps_in};
use crate::num::elementary::log::{evaluate_wide, reduce};
use crate::num::elementary::roots::root_and_rest;
use crate::num::elementary::tables::exp::power;

/// The margins for a sum that is right to a part in 2^63.6, and in 2^66.
pub(super) const LOOSE: Real = 1.00128173828125;
pub(super) const TIGHT: Real = 1.0002479553222656;

/// Whether all that is near the sum rounds to `high`.
#[inline]
pub(super) fn is_clear(sum: Double, margin: Real) -> bool
    ensures { result ≡ specs.estimate_model.is_clear (sum.high, sum.low) margin }
{
    sum.low.mul_add(margin, sum.high) == sum.high
}

/// `high` is found as in `f64::exp`, so a caller that goes on with it needn't wait for `low`.
#[inline]
pub(super) fn exp(x: Real) -> Double
    ensures { specs.exp_model.HasSteps x → (result.high, result.low) ≡ specs.estimate_model.exp x }
{
    let Steps { count, bits, rough } = steps_in(x);
    let (start, offset) = power(bits);
    let r = count.mul_add(STEP_BACK_LOW, rough);
    let square = r * r;
    let curve = (rough * rough).mul_add(rough.mul_add(FIFTH, FOURTH), rough.mul_add(THIRD, SECOND));
    let high = start.mul_add(square.mul_add(curve, r + offset), start);

    let small = square.mul_add(
        curve,
        offset.mul_add(r, count.mul_add(STEP_BACK_LOW, offset)),
    );
    Double::new(
        high,
        start.mul_add(small, start.mul_add(rough, start - high)),
    )
}

#[inline(always)]
pub(super) fn exp_m1(x: Real) -> Double
    ensures { specs.exp_model.HasSteps x → (result.high, result.low) ≡ specs.estimate_model.exp_m1 x }
{
    let Steps {
        count,
        bits,
        rough: r,
    } = steps_in(x);
    let (start, offset) = power(bits);

    // e^r - 1, whose first two terms are exact.
    let (half, half_error) = product(r * 0.5, r);
    let (gain, gain_error) = sum(r, half);
    let lower = r.mul_add(0.08333333333333333, 0.3333333333333333);
    let upper = r.mul_add(0.005555555555555556, 0.03333333333333333);
    let later = half.mul_add(half.mul_add(0.0015873015873015873, upper), lower);
    let tail = (half * r).mul_add(later, half_error + gain_error);

    // The row and the rest both lack a little of the exponent.
    let lack = count.mul_add(STEP_BACK_LOW, offset);
    let small = lack.mul_add(gain + tail, lack) + tail;

    let whole = Double::sum(start, -1.0);
    let (part, part_error) = product(start, gain);
    whole.add(Double::new(part, start.mul_add(small, part_error)))
}

#[inline(always)]
pub(super) fn tanh(x: Real) -> Double
    ensures { specs.estimate_model.HasStepsTwice x → (result.high, result.low) ≡ specs.estimate_model.tanh x }
{
    let gain = exp_m1(x + x);
    let more = Double::sum(gain.high, 2.0);
    let it = quotient(gain, Double::new(more.high, more.low + gain.low));
    Double::normalized(it.high, it.low)
}

#[inline(always)]
pub(super) fn ln_1p(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimate_model.ln_1p x }
{
    ln(Double::sum(1.0, x))
}

/// For an `x` so small that `1 + x` would lose too much of it.
#[inline]
pub(super) fn small_ln_1p(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimate_model.small_ln_1p x }
{
    Double::normalized(x, -(x * 0.5 * x))
}

#[inline(always)]
pub(super) fn atanh(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimate_model.atanh x }
{
    let twice = ln(quotient(Double::normalized(1.0, x), Double::normalized(1.0, -x)));
    Double::new(twice.high * 0.5, twice.low * 0.5)
}

#[inline(always)]
pub(super) fn hypot(long: Real, short: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimate_model.hypot long short }
{
    let ((root, rest), half): (_, Real) = (root_and_rest(long, short), 0.5);
    Double::normalized(root, rest * (half / root))
}

#[inline(always)]
fn ln(x: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimate_model.ln (x.high, x.low) }
{
    let log = evaluate_wide(reduce(to_bits(x.high), 1023.0));
    Double::normalized(log.high, log.low + x.low / x.high)
}

/// Its parts may overlap.
#[inline]
pub(super) fn quotient(top: Double, bottom: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimate_model.quotient (top.high, top.low) (bottom.high, bottom.low) }
{
    let high = top.high / bottom.high;
    let rest = (-high).mul_add(bottom.high, top.high) + (-high).mul_add(bottom.low, top.low);
    Double::new(high, rest / bottom.high)
}
