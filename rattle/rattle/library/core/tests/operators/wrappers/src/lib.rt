// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total callers of the wrapped integers.

#![total]

use core::num::{NonZero, Saturating, Wrapping};
use core::ops::{Add, Div, Neg, Sub};

pub fn comes_around() -> u8
    ensures { result ≡ 0 }
{
    Wrapping(255u8).add(Wrapping(1)).0
}

pub fn stops(level: u8) -> u8
    ensures { result ≡ level - 10 }
{
    Saturating(level).sub(Saturating(10)).0
}

pub fn least_over_minus_one() -> (i8, i8)
    ensures { (result.0 ≡ pos 0 -ℤ pos 128) × (result.1 ≡ pos 127) }
{
    (Wrapping(i8::MIN).div(Wrapping(-1)).0, Saturating(i8::MIN).neg().0)
}

pub fn size(value: NonZero<i16>) -> u16
    ensures { 0 < result × result ≤ 2 ^ 15 }
{
    value.get().unsigned_abs().min(value.unsigned_abs().get())
}

pub fn pages(bytes: NonZero<u32>, page: NonZero<u32>) -> u32
    ensures { 0 < result }
{
    bytes.div_ceil(page).get()
}
