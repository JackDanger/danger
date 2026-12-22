// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Estimates of the exponential, and of the hyperbolic functions.

use crate::num::elementary::exact::Real;
use crate::num::elementary::lanes::four::{Reals, reals};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Each, real };

/// Adding this, 1.5 * 2^52 + 1023, rounds to a whole number, whose biased exponent is then in the low bits.
const BIASED: Real = 6755399441056767.0;

/// The power of two that is nearest to e^x, and the part of it that it lacks. `x` is at most 200 in size.
#[inline(always)]
fn parts(x: Reals) -> (Reals, Reals)
    ensures {
        Each λ i.
            specs.lane_model.Counts (real x.lanes i)
            → (real result.0.lanes i, real result.1.lanes i) ≡ specs.lane_model.parts (real x.lanes i)
    }
{
    let shift = reals(BIASED);
    let shifted = x.mul_add(reals(1.4426950408889634), shift);
    let r = (shifted - shift).mul_add(reals(-0.6931471805599453), x);

    let square = r * r;
    let ratio = r.linear(2.4884316919417976e-5, 0.00019907733432120484);
    let ratio = square.mul_add(ratio, r.linear(0.001388880455280578, 0.008333283291815543));
    let ratio = square.mul_add(ratio, r.linear(0.04166666699373164, 0.16666666787200263));
    let ratio = square.mul_add(ratio, r.linear(0.49999999999643724, 0.9999999999954643));
    (Reals::from_bits(shifted.to_bits() << 52), r * ratio)
}

#[inline(always)]
pub(super) fn exp(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsExp (real x.lanes i) (real result.lanes i) }
{
    let (power, lack) = parts(x);
    power.mul_add(lack, power)
}

#[inline(always)]
pub(super) fn exp_m1(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsExpM1 (real x.lanes i) (real result.lanes i) }
{
    let (power, lack) = parts(x);
    power.mul_add(lack, power - reals(1.0))
}

#[inline(always)]
pub(super) fn cosh(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsCosh (real x.lanes i) (real result.lanes i) }
{
    let power = exp(x);
    (power + reals(1.0) / power) * reals(0.5)
}

/// Here and in `tanh`, `x` is above 0, so nothing cancels.
#[inline(always)]
pub(super) fn sinh(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsSinh (real x.lanes i) (real result.lanes i) }
{
    let growth = exp_m1(x);
    (growth + growth / (growth + reals(1.0))) * reals(0.5)
}

#[inline(always)]
pub(super) fn tanh(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsTanh (real x.lanes i) (real result.lanes i) }
{
    let growth = exp_m1(x + x);
    growth / (growth + reals(2.0))
}
