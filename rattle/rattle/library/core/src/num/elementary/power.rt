// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Powers, as the exponential of a logarithm in two floats.
//!
//! On the main path, the logarithm's high part picks the exponential's row, while its low part is still being found.

use super::common::{WHOLE, is_normal, odd};
use super::double::{Double, bits_of_number, to_bits};
use super::exact::{Real, sum};
use super::exp::{PER_STEP, exp_of_large_product, growth};
use super::log::{Reduced, ln, reduce};
use super::tables::exp::power;
use crate::intrinsics::{abs, choose_bits, trunc};
use crate::num::MaybeNan;

/// It has 67 good bits, and the high part alone has 23.
#[inline]
pub(super) fn logarithm(x: Reduced) -> Double
    ensures { (result.high, result.low) ≡ specs.power_model.logarithm (x.whole, x.small, x.rest) }
{
    let r = x.rest;
    let square = r * r;
    let (line, error) = sum(x.whole, r);
    let high = square.mul_add(r.mul_add(0.3333333333333334, -0.5), line);

    // The low part takes back all that `high` added to `line - r^2 / 2`, and adds the series from r^3 on.
    let missed = (r * MaybeNan::new(-0.5)).mul_add(r, line - high);
    let first = r.mul_add(-0.2500000000000004, 0.3333333333333334);
    let second = r.mul_add(-0.1666666665764291, 0.19999999994846776);
    let third = r.mul_add(-0.12500552410264368, 0.14286188772496453);
    let series = square.mul_add(square.mul_add(third, second), first);
    Double::new(
        high,
        (square * r).mul_add(series, missed + (x.small + error)),
    )
}

/// e^x, if x is finite and so large that all near it overflows or rounds to 0.
#[inline]
pub(super) fn out_of_range(x: Real) -> Option<Real>
    ensures { result ≡ specs.power_model.out_of_range x }
{
    if abs(x) > 750.0 && abs(x) < 1e300 {
        Some(if x < 0.0 {
            0.0
        } else {
            MaybeNan::new(f64::INFINITY)
        })
    } else {
        None
    }
}

/// e^(log * y), unless that exponent is from about 698 to 750 in size, or nearly infinite.
#[inline]
fn raised(log: Double, y: Real) -> Option<Real>
    ensures { result ≡ specs.power_model.raised (log.high, log.low) y }
{
    let shifted = log.high.mul_add(y * PER_STEP, WHOLE);
    let count = shifted - WHOLE;
    if !(abs(count) < 129000.0) {
        return out_of_range(log.high * y);
    }

    // The first part of a step has 35 bits, so `back` is exact. Its addend is `WHOLE` times that part.
    let back = shifted.mul_add(-0.0054152123482253955, 36581922470400.0);
    let r = y.mul_add(
        log.low,
        count.mul_add(1.0082281460997769e-13, y.mul_add(log.high, back)),
    );
    let (start, offset) = power(bits_of_number(shifted));
    Some(start.mul_add(growth(offset, r, r), start))
}

/// The float that has these bits, to the power `y`, if it is normal and above 0.
#[inline(always)]
fn moderate_power(bits: u64, y: Real) -> Option<Real>
    ensures { result ≡ specs.power_model.moderate_power bits y }
{
    if is_normal(bits) {
        raised(logarithm(reduce(bits, 1023.0)), y)
    } else {
        None
    }
}

#[inline]
pub(super) fn is_whole(x: Real) -> bool
    ensures { result ≡ specs.power_model.is_whole x }
{
    trunc(x) == x
}

/// `x` isn't negative.
#[inline]
fn size_power(x: Real, y: Real) -> Real
    ensures { result ≡ specs.power_model.size_power x y }
{
    match moderate_power(to_bits(x), y) {
        Some(power) => power,
        None => exp_of_large_product(ln(x), y),
    }
}

#[inline(never)]
fn any_power(base: f64, exponent: f64) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.power_model.any_power base exponent }
{
    if exponent == 0.0 || base == 1.0 {
        return 1.0;
    }
    if base.to_bits() == 0 && exponent > 0.0 {
        return 0.0;
    }

    let (x, y) = (MaybeNan::new(base), MaybeNan::new(exponent));
    if !is_whole(y) && base < 0.0 && base >= f64::MIN {
        return choose_bits(x.sqrt());
    }

    let size: Real = if base == -1.0 {
        1.0
    } else {
        size_power(abs(x), y)
    };
    let is_odd = is_whole(y) && !is_whole(y * 0.5);
    if is_odd {
        odd(base, size)
    } else {
        choose_bits(size)
    }
}

impl f64 {
    pub fn powf(self, exponent: f64) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.powf self exponent) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.power_model.powf self exponent }
    {
        match moderate_power(self.to_bits(), MaybeNan::new(exponent)) {
            Some(power) => choose_bits(power),
            None => any_power(self, exponent),
        }
    }
}
