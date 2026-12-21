// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One lane that overflows is enough for a panic.

#![dialect(Rust)]

use std::simd::prelude::*;

fn main() {
    let _ = i16x8::from_array([0, 0, 0, 0, 0, 0, 0, i16::MIN]).strict_add(i16x8::splat(-1));
}
