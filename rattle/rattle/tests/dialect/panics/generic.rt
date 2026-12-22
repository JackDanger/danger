// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic arithmetic is checked in Rattle too.

use core::ops::Mul;

fn square<T: Copy + Mul<Output = T>>(value: T) -> T {
    value * value
}

fn main() -> u8 {
    square(16)
}
