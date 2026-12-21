// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rounding from a product with the first bits of a power of ten. It answers only where the product's error can't
//! change how the number rounds.

use super::format::Format;
use super::powers::power_of_ten;
use crate::intrinsics::leading_zeros;
use crate::marker::Model;

#[derive(Clone, Copy)]
pub(super) enum Estimate {
    /// The bits of the nearest float.
    Bits(u64),
    /// The number is close to halfway from `significand * 2^exponent` times the least float to the next one.
    NearTie { significand: u64, exponent: u64 },
}

impl Model for Estimate {
    ghost Value = { specs.rounding.Estimate };

    ghost Bits = { λ bits. specs.rounding.settled bits };

    ghost NearTie = { λ significand exponent. specs.rounding.near_tie significand exponent };
}

/// For any number from `digits` to `digits + more`, times `10^(power - 342)`.
#[inline]
pub(super) fn estimate(digits: u64, more: u64, power: u64, format: Format) -> Estimate
    requires { (0 < digits) × (more ≤ 1) × (more * 2 ^ 58 ≤ digits) × (power ≤ 650) }
    ensures {
        (num den : ℕ) → 0 < den
            → specs.rounding.IsBetween num den digits (digits + more) (power - 342) (342 - power)
            → specs.rounding.Estimates format num den result
    }
{
    // The product counts units of 2^(scale_of(power) - zeros - 1138).
    let (shifted, zeros) = normalized(digits);
    let high = high_product(shifted, power);
    let upper = high >> 63;
    let above = scale_of(power) + format.lowest() + 63 + upper;
    let below = zeros + 1138 + format.digits();
    if above >= below {
        let width = 2 + slack(more, zeros);
        if let Some(bits) = settle(
            high,
            width,
            63 + upper - format.digits(),
            above - below,
            format,
        ) {
            return Estimate::Bits(bits);
        }
    }
    estimate_wide(digits, more, power, format)
}

/// The same with all 128 bits of the power, and for numbers below the normal floats.
#[inline(never)]
fn estimate_wide(digits: u64, more: u64, power: u64, format: Format) -> Estimate
    requires { (0 < digits) × (more ≤ 1) × (more * 2 ^ 58 ≤ digits) × (power ≤ 650) }
    ensures {
        (num den : ℕ) → 0 < den
            → specs.rounding.IsBetween num den digits (digits + more) (power - 342) (342 - power)
            → specs.rounding.Estimates format num den result
    }
{
    let (shifted, zeros) = normalized(digits);
    let product = wide_product(shifted, power);
    let upper = (product >> 125) as u64;
    let above = scale_of(power) + format.lowest() + 63 + upper;
    let below = zeros + 1138 + format.digits();
    let width = 2 + ((slack(more, zeros) as u128) << 62);
    let (exponent, lacking) = if above >= below {
        (above - below, 0)
    } else {
        (0, below - above)
    };
    settle_wide(
        product,
        width,
        125 + upper - format.digits() + lacking,
        exponent,
        format,
    )
}

/// `power_of_ten(power) * 2^(result - 1266)` is `10^(power - 342)`, or just below it.
#[inline]
fn scale_of(power: u64) -> u64
    requires { power ≤ 650 }
    ensures { result ≡ specs.powers.power_scale power }
{
    (power * 217706 + 58980) / 65536 + 2
}

/// The digits shifted up until the top bit is set, and by how much.
#[inline]
fn normalized(digits: u64) -> (u64, u64)
    requires { 0 < digits }
    ensures shifted { result.0 ≡ digits * 2 ^ result.1 }
    ensures top { (2 ^ 63 ≤ result.0) × (result.1 ≤ 63) }
    ensures few { 2 ^ 58 ≤ digits → result.1 ≤ 5 }
{
    let zeros = leading_zeros(digits);
    (digits << zeros, zeros)
}

/// The upper 64 bits of the product with the power's upper word.
#[inline]
fn high_product(shifted: u64, power: u64) -> u64
    requires { (2 ^ 63 ≤ shifted) × (power ≤ 650) }
    ensures top { 2 ^ 62 ≤ result }
    ensures product { specs.powers.IsProduct result 64 shifted power }
{
    let row = power_of_ten(power) >> 64;
    ((shifted as u128 * row) >> 64) as u64
}

/// The upper 126 bits of the product with the whole power.
fn wide_product(shifted: u64, power: u64) -> u128
    requires { (2 ^ 63 ≤ shifted) × (power ≤ 650) }
    ensures top { (2 ^ 124 ≤ result) × (result < 2 ^ 126) }
    ensures product { specs.powers.IsProduct result 126 shifted power }
{
    let row = power_of_ten(power);
    let upper = shifted as u128 * (row >> 64);
    let lower = shifted as u128 * (row & 0xffff_ffff_ffff_ffff);
    (upper + (lower >> 64)) >> 2
}

/// What the digits that were dropped add to the error, in units of the product's upper word.
#[inline]
fn slack(more: u64, zeros: u64) -> u64
    requires { (more ≤ 1) × (zeros < 64) × (0 < more → zeros ≤ 5) }
    ensures value { result ≡ more * 2 ^ zeros }
    ensures small { result ≤ 32 }
{
    more << zeros
}

/// The number is from `high` up to `high + width`, and the float has no room for the last `dropped` bits.
#[inline]
fn settle(high: u64, width: u64, dropped: u64, exponent: u64, format: Format) -> Option<u64>
    requires sizes { (width ≤ 64) × (10 ≤ dropped) × (dropped < 64) × (exponent < 4000) }
    requires kept { specs.rounding.IsSignificand format (high / 2 ^ dropped) exponent }
    ensures {
        (num den bits : ℕ) → 0 < den → specs.rounding.IsWithin format num den high width dropped exponent
            → result ≡ Some bits → specs.rounding.IsNearest format num den bits
    }
{
    let (kept, rest, half) = cut(high, dropped);
    if half.wrapping_sub(rest) < width {
        return None;
    }
    Some(format.join(kept + (rest > half) as u64, exponent))
}

fn settle_wide(product: u128, width: u128, dropped: u64, exponent: u64, format: Format) -> Estimate
    requires sizes {
        (product < 2 ^ 126) × (width ≤ 2 ^ 70) × (72 ≤ dropped) × (exponent ≤ specs.rounding.low format + 1065)
    }
    requires kept { specs.rounding.IsSignificand format (product / 2 ^ dropped) exponent }
    ensures {
        (num den : ℕ) → 0 < den → specs.rounding.IsWithin format num den product width dropped exponent
            → specs.rounding.Estimates format num den result
    }
{
    if dropped > 127 {
        return Estimate::Bits(0);
    }
    let (kept, rest, half) = cut_wide(product, dropped);
    let significand = kept as u64;
    if rest > half {
        return Estimate::Bits(format.join(significand + 1, exponent));
    }
    if half - rest >= width {
        return Estimate::Bits(format.join(significand, exponent));
    }
    Estimate::NearTie {
        significand,
        exponent,
    }
}

/// What is kept, what is dropped, and half of the last bit that is kept.
#[inline]
fn cut(number: u64, dropped: u64) -> (u64, u64, u64)
    requires { (0 < dropped) × (dropped < 64) }
    ensures { specs.rounding.IsCut number dropped result.0 result.1 result.2 }
{
    (
        number >> dropped,
        number & ((1 << dropped) - 1),
        1 << (dropped - 1),
    )
}

fn cut_wide(number: u128, dropped: u64) -> (u128, u128, u128)
    requires { (0 < dropped) × (dropped < 128) }
    ensures { specs.rounding.IsCut number dropped result.0 result.1 result.2 }
{
    (
        number >> dropped,
        number & ((1 << dropped) - 1),
        1 << (dropped - 1),
    )
}
