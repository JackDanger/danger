// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `vec!` asks the allocator for zeros, however its literal is spelled.

use std::alloc::{AllocError, Allocator, Heap};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static ZEROS: AtomicUsize = AtomicUsize::new(0);

struct Counting;

#[global_allocator]
static COUNTING: Counting = Counting;

unsafe impl Allocator for Counting {
    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        Heap.allocate(size, align)
    }

    fn allocate_zeroed(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        ZEROS.store(size, Relaxed);
        Heap.allocate_zeroed(size, align)
    }

    unsafe fn deallocate(&self, block: *mut u8, size: usize, align: usize) {
        unsafe { Heap.deallocate(block, size, align) }
    }

    unsafe fn reallocate(
        &self,
        block: *mut u8,
        size: usize,
        new_size: usize,
        align: usize,
    ) -> Result<*mut u8, AllocError> {
        unsafe { Heap.reallocate(block, size, new_size, align) }
    }
}

/// How many bytes of zeros it asks for.
macro_rules! asked {
    ($value:expr) => {{
        ZEROS.store(0, Relaxed);
        let _made = vec![$value; 100];
        ZEROS.load(Relaxed)
    }};
}

fn main() {
    println!("{:?}", [asked!(0), asked!(0x00), asked!(0b0_u16), asked!(b'\0'), asked!(0e0), asked!(false)]);
    println!("{:?}", [asked!(0x01), asked!(-0.0), asked!(true)]);
}
