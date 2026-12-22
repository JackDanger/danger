// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A literal index past the vector panics, as any other does.

use std::simd::prelude::*;

fn main() -> u8 {
    u8x4::splat(0).swizzle([0, 4])[0]
}
