// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One lane of zero is enough for a panic.

#![dialect(Rust)]

use std::simd::prelude::*;

fn main() {
    let _ = i32x4::splat(1) % i32x4::from_array([1, 2, 3, 0]);
}
