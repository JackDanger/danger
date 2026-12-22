// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller learns what `as` gives from a float.
#![dialect(Rust)]

pub fn byte(x: f64) -> u8
    ensures { result ≡ specs.float_as_unsigned 8 x }
{
    x as u8
}

pub fn wide(x: f32) -> i128
    ensures { result ≡ specs.float_as_signed 128 x }
{
    x as i128
}
