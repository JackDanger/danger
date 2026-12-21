// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block that one thread allocates outlives it, and another frees it. Blocks may be larger than a chunk.

#![total]

use bump::PerThread;
use std::thread;

fn main() -> u8 {
    let (there, here) = thread::join(|| Box::new_in(20u8, PerThread), || Box::new_in(21u8, PerThread));
    let mut large = Vec::with_capacity_in(100000, PerThread);
    large.push(1u8);
    let after = Box::new_in(0u8, PerThread);
    there.wrapping_add(*here).wrapping_add(large[0]).wrapping_add(*after)
}
