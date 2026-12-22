// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion whose frames are mostly vectors of a generic length.

#![dialect(Rust)]

use std::simd::{LaneCount, Simd, SupportedLaneCount};

fn sum<const N: usize>(a: Simd<u8, N>, n: u32) -> Simd<u8, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    let b = a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a;
    if n == 0 { b } else { sum(b, n - 1) }
}

fn main() {
    sum(Simd::<u8, 16>::splat(1), 999);
}
