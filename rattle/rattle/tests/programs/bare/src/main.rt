// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program without `std` that picks its allocator.

#![total]

use alloc::boxed::Box;
use bump::PerThread;

#[global_allocator]
static HEAP: PerThread = PerThread;

fn main() -> u8
    ensures { result ≡ 5 }
{
    *Box::new(5)
}
