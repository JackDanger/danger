// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums and products of floats, with the errors of their rounding.

use crate::num::MaybeNan;

pub(super) type Real = MaybeNan<f64>;

/// `a + b` as a rounded sum and its error. `b` has no greater exponent than `a`, or else `a` is a
/// multiple of `b`'s last place.
#[inline]
pub(super) fn sum(a: Real, b: Real) -> (Real, Real)
    ensures { result ≡ specs.double.fast_sum a b }
{
    let s = a + b;
    (s, (a - s) + b)
}

/// `a * b` as a rounded product and its error.
#[inline]
pub(super) fn product(a: Real, b: Real) -> (Real, Real)
    ensures { result ≡ specs.double.product a b }
{
    let p = a * b;
    (p, a.mul_add(b, -p))
}
