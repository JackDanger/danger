// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's cast from a float has no goal. It gives its value, and even a temporary has its type's range.

#![dialect(Rust)]

fn halve(level: u8) -> u8
    requires { level < 256 }
{
    level / 2
}

fn shade(level: f64) -> u8 {
    halve(level as u8)
}

fn offset(distance: f32) -> isize {
    distance as isize
}

fn toward_zero() -> i64
    ensures { result ≡ pos 2 }
{
    2.75f64 as i64
}

fn too_bright() -> u8
    ensures { result ≡ 255 }
{
    300.0f32 as u8
}
