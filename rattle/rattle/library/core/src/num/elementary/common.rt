// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What several of the functions share.

use super::double::{Double, from_bits};
use super::exact::Real;
use crate::intrinsics::{choose_bits, truncating_cast, wrapping_sub};
use crate::num::MaybeNan;

/// Below this size, 2^-30, an odd function that starts with `x + x^3` rounds to `x`.
pub(super) const SMALL: f64 = 9.313225746154785e-10;

/// The same, 2^-60, for one that starts with `x + x^2`.
pub(super) const TINY: f64 = 8.673617379884035e-19;

/// Adding this, 1.5 * 2^52, rounds to a whole number, which is then in the low bits.
pub(super) const WHOLE: Real = 6755399441055744.0;

/// Adding this, 1.5 * 2^45, rounds to a multiple of 1/128, whose count is then in the low bits.
pub(super) const WHOLE_128THS: Real = 52776558133248.0;

/// Whether these are the bits of a normal number above 0.
#[inline]
pub(super) fn is_normal(bits: u64) -> bool
    ensures { result ≡ specs.log_model.are_normal bits }
{
    wrapping_sub(bits, 1 << 52) < 0x7fe << 52
}

/// Whether the size of `x` is from `low` up to `high`, which have few digits. On bits, that takes one comparison.
#[inline(always)]
pub(super) fn is_between(x: f64, low: f64, high: f64) -> bool
    ensures { specs.exp_model.IsBetween x low high result }
{
    wrapping_sub(leading_bits(x), leading_bits(low))
        < wrapping_sub(leading_bits(high), leading_bits(low))
}

/// The 32 bits after the sign.
#[inline(always)]
fn leading_bits(x: f64) -> u32
    ensures { result ≡ specs.f64.to_bits x / 2 ^ 31 % 2 ^ 32 }
{
    truncating_cast(x.to_bits() >> 31)
}

#[inline]
pub(super) fn rounded(x: Double) -> Real
    ensures { result ≡ specs.exp_model.rounded (x.high, x.low) }
{
    x.high + x.low
}

/// `a + b * x + c * x^2 + d * x^3`
#[inline]
pub(super) fn cubic(x: Real, a: Real, b: Real, c: Real, d: Real) -> Real
    ensures { result ≡ specs.arc_model.cubic x a b c d }
{
    (x * x).mul_add(x.mul_add(d, c), x.mul_add(b, a))
}

/// 1 or -1, with the sign of `x`.
#[inline]
pub(super) fn sign(x: f64) -> Real
    ensures { result ≡ specs.arc_model.sign x }
{
    from_bits((x.to_bits() >> 63) * (1 << 63) + (1023 << 52))
}

/// An odd function's value at `x`, given its value at the size of `x`.
#[inline]
pub(super) fn odd(x: f64, size: Real) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.exp_model.odd x size }
{
    choose_bits(if x.to_bits() >> 63 == 1 { -size } else { size })
}

/// The same by a product, for the middle of a computation, where it needs no branch.
#[inline]
pub(super) fn signed(x: f64, size: Real) -> Real
    ensures { result ≡ specs.power_model.signed x size }
{
    MaybeNan::new(f64::copysign(1.0, x)) * size
}
