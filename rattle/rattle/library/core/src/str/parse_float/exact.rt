// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the digits and the power of ten are both floats, one operation rounds once.

use super::format::Format;
use crate::intrinsics::bit_cast;

const DOUBLE_TENS: &[f64; 23] = &[
    1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
    1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
];

const SINGLE_TENS: &[f32; 11] = &[1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10];

/// The bits of the float nearest to `digits * 10^(power - 342)`.
#[inline]
pub(super) fn exactly(digits: u64, power: u64, format: Format) -> Option<u64>
    ensures {
        (bits : ℕ) → result ≡ Some bits → (digits ≤ 2 ^ 53)
            × specs.rounding.IsNearest format (digits * 10 ^ (power - 342)) (10 ^ (342 - power)) bits
    }
{
    match format {
        Format::Single => exactly_single(digits, power),
        Format::Double => exactly_double(digits, power),
    }
}

#[inline]
fn exactly_double(digits: u64, power: u64) -> Option<u64>
    ensures {
        (bits : ℕ) → result ≡ Some bits → (digits ≤ 2 ^ 53)
            × specs.rounding.IsNearest specs.rounding.binary64 (digits * 10 ^ (power - 342)) (10 ^ (342 - power)) bits
    }
{
    if digits > 0x20_0000_0000_0000 || power < 342 - 22 || power > 342 + 22 {
        return None;
    }
    let number = digits as i64 as f64;
    let scaled = if power < 342 {
        number / double_ten_to(342 - power)
    } else {
        number * double_ten_to(power - 342)
    };
    Some(bit_cast(scaled))
}

#[inline]
fn exactly_single(digits: u64, power: u64) -> Option<u64>
    ensures {
        (bits : ℕ) → result ≡ Some bits → (digits ≤ 2 ^ 53)
            × specs.rounding.IsNearest specs.rounding.binary32 (digits * 10 ^ (power - 342)) (10 ^ (342 - power)) bits
    }
{
    if digits > 0x100_0000 || power < 342 - 10 || power > 342 + 10 {
        return None;
    }
    let number = digits as i64 as f32;
    let scaled = if power < 342 {
        number / single_ten_to(342 - power)
    } else {
        number * single_ten_to(power - 342)
    };
    let bits: u32 = bit_cast(scaled);
    Some(bits as u64)
}

#[inline]
fn double_ten_to(power: u64) -> f64
    requires { power ≤ 22 }
    ensures { specs.rounding.IsTenTo power result }
{
    DOUBLE_TENS[power as usize]
}

#[inline]
fn single_ten_to(power: u64) -> f32
    requires { power ≤ 10 }
    ensures { specs.rounding.IsTenTo power result }
{
    SINGLE_TENS[power as usize]
}
