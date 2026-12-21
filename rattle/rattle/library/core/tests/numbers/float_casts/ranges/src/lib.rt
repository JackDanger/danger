// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cast's range follows from a test of the float.

#![total]

mod saturating;

pub fn cell(x: f64) -> u8 {
    if x.is_sign_positive() && x < 256.0 { x.floor() as u8 } else { 0 }
}

pub fn doubled(x: f32) -> f32 {
    if x.is_finite() { x + x } else { 0.0 }
}

pub fn no_nan(x: f64) -> f64
    ensures { specs.NotNan result }
{
    x.max(0.0).min(1.0)
}

pub fn turned(x: f64) -> bool
    ensures { result ≡ true }
{
    x.abs().copysign(-1.0).is_sign_negative()
}

pub fn three() -> f64
    ensures { result ≡ specs.from_bits 0x4008000000000000 }
{
    f64::from(3u8)
}
