// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Estimates near the ends of the range, where a part of a pair would overflow or lose digits.

use super::estimate::{minus, plus};
use crate::intrinsics::{abs, choose_bits};
use crate::num::MaybeNan;
use crate::num::elementary::double::Double;
use crate::num::elementary::exact::Real;
use crate::num::elementary::exp::{evaluate, reduce};

/// A slack for an exponent that is all but exact: 2^-65.
pub(super) const SLACK: Real = 2.710505431213761e-20;

/// `sinh` or `cosh`, which round alike here, with that sign.
#[inline(never)]
pub(super) fn hyperbolic(size: f64, sign: f64) -> Option<f64>
    ensures { specs.estimates.IsHalfPower size sign result }
{
    if !(size < 712.0) {
        return None;
    }
    let Some(half) = exp(
        minus(Double::exactly(MaybeNan::new(size)), Double::ln_2()),
        SLACK,
    ) else {
        return None
    };
    Some(half.copysign(sign))
}

/// The float nearest to `e^z`, if that is the same for each exponent within about the slack of `z`.
#[inline(never)]
pub(super) fn exp(z: Double, slack: Real) -> Option<f64>
    ensures { specs.estimates.IsFarPower (z.high, z.low) slack result }
{
    if !(abs(z.high) > 600.0 && abs(z.high) < 712.0) {
        return None;
    }

    // This is the logarithm of 2^640.
    let shift = Double::new(443.614195558365, 6.310448934143139e-16);
    if z.high < 0.0 {
        return scaled(plus(z, shift), 2.191809349008403e-193, slack);
    }
    scaled(minus(z, shift), 4.562440617622195e192, slack)
}

/// `e^z * scale`, from a bound on each side. They are at least 2^-433 from the estimate, for an underflow in `bound`.
#[inline]
fn scaled(z: Double, scale: Real, slack: Real) -> Option<f64>
    ensures { specs.estimates.IsScaled (z.high, z.low) scale slack result }
{
    let power = evaluate(reduce(z));
    let reach = power.high.mul_add(slack, 4.5082903407156913e-131);
    let (below, above) = (bound(power, -reach, scale), bound(power, reach, scale));
    if below.to_bits() != above.to_bits() {
        return None;
    }
    Some(below)
}

#[inline(always)]
fn bound(power: Double, reach: Real, scale: Real) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.estimates.bound (power.high, power.low) reach scale }
{
    choose_bits(power.high.mul_add(scale, (power.low + reach) * scale))
}
