// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same checks, in a library that C's `main` calls.

mod checks;

use std::alloc::Heap;

#[global_allocator]
static HEAP: Heap = Heap;

#[unsafe(no_mangle)]
pub extern "C" fn check_alignment(widest: usize) -> usize {
    checks::run(widest) as usize
}
