// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program's names don't change what the allocator's macros write.

macro_rules! global_allocator {
    ($($item:tt)*) => {};
}

mod default_allocator {}

const size: u8 = 7;

#[global_allocator]
static HEAP: std::alloc::Heap = std::alloc::Heap;

fn main() -> u8 {
    *Box::new(size)
}
