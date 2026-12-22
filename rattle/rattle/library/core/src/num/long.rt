// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arithmetic with two results, at any width.
//!
//! At 128 bits, MIR's products are declined by an optimizer or slower, so each macro has its own code for that width.

use crate::intrinsics::{self, truncating_cast};

macro_rules! overflowing_mul {
    (u128, $a:expr, $b:expr) => {
        $crate::num::long::overflowing_mul_u128($a, $b)
    };
    (i128, $a:expr, $b:expr) => {
        ($crate::intrinsics::wrapping_mul($a, $b), $crate::num::long::product_overflows_i128($a, $b))
    };
    ($T:ident, $a:expr, $b:expr) => {
        $crate::intrinsics::overflowing_mul::<$T, ($T, bool)>($a, $b)
    };
}

/// The second expression is for 128 bits.
macro_rules! unless_long {
    (u128, $short:expr, $long:expr) => { $long };
    (i128, $short:expr, $long:expr) => { $long };
    ($T:ident, $short:expr, $long:expr) => { $short };
}

pub(super) use {overflowing_mul, unless_long};

/// The product of the high halves is never needed: it overflows unless it is 0.
#[inline]
pub(super) const fn overflowing_mul_u128(a: u128, b: u128) -> (u128, bool)
    ensures { (result.0 ≡ (a * b) % 2 ^ 128) × (result.1 ≡ leb (2 ^ 128) (a * b)) }
{
    let (a_high, a_low): (u64, u64) = (truncating_cast(a >> 64), truncating_cast(a));
    let (b_high, b_low): (u64, u64) = (truncating_cast(b >> 64), truncating_cast(b));

    let (low, over): (u64, u64) = intrinsics::carrying_mul_add(a_low, b_low, 0, 0);
    let (middle, upper): (u64, u64) = intrinsics::carrying_mul_add(a_high, b_low, over, 0);
    let (high, more): (u64, u64) = intrinsics::carrying_mul_add(a_low, b_high, middle, 0);

    (((high as u128) << 64) + low as u128, (upper | more != 0) | (a_high != 0) & (b_high != 0))
}

/// By long multiplication of halves.
#[inline]
pub(super) const fn carrying_mul_add_u128(a: u128, b: u128, carry: u128, term: u128) -> (u128, u128)
    ensures { result.0 + result.1 * 2 ^ 128 ≡ a * b + carry + term }
{
    let (a_high, a_low): (u64, u64) = (truncating_cast(a >> 64), truncating_cast(a));
    let (b_high, b_low): (u64, u64) = (truncating_cast(b >> 64), truncating_cast(b));

    let (first, over): (u64, u64) =
        intrinsics::carrying_mul_add(a_low, b_low, truncating_cast(carry), truncating_cast(term));
    let (middle, upper): (u64, u64) = intrinsics::carrying_mul_add(a_high, b_low, over, truncating_cast(carry >> 64));
    let (second, more): (u64, u64) = intrinsics::carrying_mul_add(a_low, b_high, middle, truncating_cast(term >> 64));
    let (third, fourth): (u64, u64) = intrinsics::carrying_mul_add(a_high, b_high, upper, more);

    (((second as u128) << 64) + first as u128, ((fourth as u128) << 64) + third as u128)
}

#[inline]
pub(super) const fn product_overflows_i128(a: i128, b: i128) -> bool
    ensures { specs.int.FalseIf result (specs.int.Fits 128 (a *ℤ b)) }
{
    let (low_a, low_b): (i64, i64) = (truncating_cast(a), truncating_cast(b));
    if (low_a as i128 == a) & (low_b as i128 == b) {
        return false;
    }

    let largest = i128::MAX as u128 + ((a < 0) != (b < 0)) as u128;
    let (low, high) = carrying_mul_add_u128(a.unsigned_abs(), b.unsigned_abs(), 0, 0);
    high != 0 || low > largest
}
