// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Estimates of the logarithm, and of the functions that come from it.

use super::exp::exp;
use crate::num::elementary::exact::Real;
use crate::num::elementary::lanes::four::{Reals, reals};
use crate::num::elementary::lanes::log::split;

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Each, real };

/// Below this size, 2^-13, an odd function that starts with `x + x^3` rounds to `x`.
const SMALL: Real = 0.0001220703125;

/// The same, 2^-28, for one that starts with `x + x^2`.
const TINY: Real = 3.725290298461914e-9;

/// For a normal number above 0. It is off by a part in 2^44, which is enough for `powf`.
#[inline(always)]
fn ln_of(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsLn (real x.lanes i) (real result.lanes i) }
{
    let (twos, m, _) = split(x.to_bits());
    let one = reals(1.0);
    let s = (m - one) / (m + one);

    let square = s * s;
    let fourth = square * square;
    let ratio = square.linear(0.19638364791322843, 0.2217221433919591);
    let ratio = fourth.mul_add(
        ratio,
        square.linear(0.28572213528377377, 0.39999994447919085),
    );
    let ratio = fourth.mul_add(ratio, square.linear(0.6666666668100812, 1.99999999999994));
    twos.mul_add(reals(0.6931471805599453), s * ratio)
}

#[inline(always)]
pub(super) fn ln_1p(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsLn1p (real x.lanes i) (real result.lanes i) }
{
    // A sum below 2 is exact.
    x.abs().if_below(reals(TINY), x, ln_of(x + reals(1.0)))
}

#[inline(always)]
pub(super) fn asinh(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsAsinh (real x.lanes i) (real result.lanes i) }
{
    x.if_below(reals(SMALL), x, ln_of(x + x.mul_add(x, reals(1.0)).sqrt()))
}

#[inline(always)]
pub(super) fn acosh(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsAcosh (real x.lanes i) (real result.lanes i) }
{
    ln_of(x + x.mul_add(x, reals(-1.0)).sqrt())
}

#[inline(always)]
pub(super) fn atanh(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsAtanh (real x.lanes i) (real result.lanes i) }
{
    let one = reals(1.0);
    x.if_below(reals(SMALL), x, ln_of((one + x) / (one - x)) * reals(0.5))
}

#[inline(always)]
pub(super) fn cbrt(x: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsCbrt (real x.lanes i) (real result.lanes i) }
{
    exp(reals(0.3333333333333333) * ln_of(x))
}

/// It is 0, which is never sure, where the power is far out of range.
#[inline(always)]
pub(crate) fn powf(x: Reals, y: Reals) -> Reals
    ensures { Each λ i. specs.lane_model.IsPower (real x.lanes i) (real y.lanes i) (real result.lanes i) }
{
    let exponent = y * ln_of(x);
    exponent
        .abs()
        .if_below(reals(100.0), exp(exponent), reals(0.0))
}
