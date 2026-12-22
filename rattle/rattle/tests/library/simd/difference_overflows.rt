// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One lane that overflows is enough for a panic.

#![dialect(Rust)]

use std::simd::prelude::*;

fn main() {
    let _ = u64x2::from_array([1, 0]).strict_sub(u64x2::splat(1));
}
