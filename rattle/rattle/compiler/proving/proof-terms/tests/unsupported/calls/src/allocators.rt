// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A global allocator that is written out.

use std::alloc::program::{Held, Lease, allocate, allocate_zeroed, deallocate};
use std::alloc::{AllocError, Allocator, Heap};

static HEAP: Heap = Heap;

#[unsafe(defines(Held))]
type Leased = Lease<Heap>;

#[unsafe(defines(deallocate))]
unsafe fn as_the_macro_writes(block: *mut u8, size: usize, align: usize) {
    unsafe { Allocator::deallocate(&HEAP, block, size, align) }
}

// Limit: A global allocator whose code differs from what `global_allocator!` writes.
// Error: `global_allocator!` didn't write
// Wrong: it swaps the size and the alignment
#[unsafe(defines(allocate))]
fn swapped(size: usize, align: usize) -> Result<*mut u8, AllocError> {
    Allocator::allocate(&HEAP, align, size)
}

// Limit: A global allocator whose code differs from what `global_allocator!` writes.
// Error: `global_allocator!` didn't write
// Wrong: it doesn't clear the block
#[unsafe(defines(allocate_zeroed))]
fn other_method(size: usize, align: usize) -> Result<*mut u8, AllocError> {
    Allocator::allocate(&HEAP, size, align)
}
