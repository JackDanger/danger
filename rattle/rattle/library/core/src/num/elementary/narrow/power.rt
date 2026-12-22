// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The short paths of `powf` and `hypot`.

use super::log::{Reduced, reduce_narrow};
use super::{UNCLEAR, widen};
use crate::hint::select_unpredictable;
use crate::intrinsics::{abs, truncating_cast};
use crate::num::MaybeNan;
use crate::num::elementary::double::bits_of_number;
use crate::num::elementary::exact::Real;
use crate::num::elementary::power::is_whole;
use crate::num::elementary::tables::narrow_power::scaled_power;

/// Adding this, 1.5 * 2^46, rounds to a multiple of 1/64, whose count is then in the low bits.
const WHOLE_64THS: Real = 105553116266496.0;

#[inline(always)]
pub(super) fn powf(x: f32, y: f32) -> Real
    ensures {
        specs.narrow_model.Decides result (specs.power_model.powf x y)
        × specs.narrow_model.FindsNearest result (specs.elementary.powf x y)
    }
{
    // `raised` would decline +0 and a negative base too, but only after most of its work.
    let bits = x.to_bits();
    if truncating_cast::<u32, i32>(bits) <= 0 {
        return if bits == 0 && y > 0.0 { 0.0 } else { UNCLEAR };
    }

    let (x, y) = (reduce_narrow(bits), MaybeNan::new(widen(y)));
    match raised(x, y) {
        Some(estimate) => estimate,
        None => saturated(x, y),
    }
}

/// The power of a base below 0, which `powf` leaves out.
#[inline]
pub(super) fn negative_power(x: f32, y: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.power_model.powf x y) }
{
    let y = MaybeNan::new(widen(y));
    if !(x < 0.0 && is_whole(y)) {
        return UNCLEAR;
    }
    match raised(reduce_narrow(x.abs().to_bits()), y) {
        Some(size) => select_unpredictable(is_whole(y * 0.5), size, -size),
        None => UNCLEAR,
    }
}

/// log2(x), off by less than a part in 2^17.
#[inline]
fn rough_log2(x: Reduced) -> Real
    ensures { result ≡ specs.narrow_power_model.rough (x.power, x.rest) }
{
    (x.rest * x.rest).mul_add(
        -0.721347520426959,
        x.rest.mul_add(1.4426950408889634, x.power),
    )
}

/// 2^(y * log2(x)). The logarithm's first terms pick the row, while its last are still being found.
#[inline(always)]
fn raised(x: Reduced, y: Real) -> Option<Real>
    ensures { result ≡ specs.narrow_power_model.raised (x.power, x.rest) y }
{
    let (r, rough) = (x.rest, rough_log2(x));
    let shifted = y.mul_add(rough, WHOLE_64THS);

    // A base that isn't a normal number above 0 passes only where `y` is 0, and any base then gives 1.
    let back = WHOLE_64THS - shifted;
    if !(abs(back) < 124.0) {
        return None;
    }

    // With the two of `rough`, these terms are fitted to log2(1 + r).
    let square = r * r;
    let later = square.mul_add(
        0.28854360576262217,
        r.mul_add(-0.36067835006939164, 0.4808983469413031),
    );
    let s = y.mul_add((square * r).mul_add(later, rough), back);

    // This polynomial is fitted to 2^s, and divided by its last coefficient, which `start` has.
    let start = scaled_power(bits_of_number(shifted));
    let lower = s.mul_add(12.48818102977544, 18.01663684135743);
    Some(start * (s * s).mul_add(s + 4.328086394381802, lower))
}

/// 0 or infinity, where the power surely rounds to that.
#[inline]
fn saturated(x: Reduced, y: Real) -> Real
    ensures { result ≡ specs.narrow_power_model.saturated (x.power, x.rest) y }
{
    let rough = rough_log2(x);
    let exponent = y * rough;

    // The base has to be a normal number, and `y` finite.
    if !(rough < 129.0 && abs(exponent) < 1e78) {
        UNCLEAR
    } else if exponent < -153.0 {
        0.0
    } else if exponent > 130.0 {
        MaybeNan::new(f64::INFINITY)
    } else {
        UNCLEAR
    }
}

#[inline]
pub(super) fn hypot(x: f32, y: f32) -> Real
    ensures {
        specs.narrow_model.Decides result (specs.power_model.hypot x y)
        × specs.narrow_model.FindsNearest result (specs.elementary.hypot x y)
    }
{
    // Both squares are exact, so fusing one with the sum would only make it wait for the other.
    let (x, y) = (MaybeNan::new(widen(x)), MaybeNan::new(widen(y)));
    let squares = x * x + y * y;

    // This leaves out a NaN, and a root that is subnormal as an `f32`. An infinite one is right.
    if !(squares > 1e-74) {
        return UNCLEAR;
    }
    squares.sqrt()
}
