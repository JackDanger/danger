// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector with no room never asks its allocator.

use std::alloc::{AllocError, Allocator, Global};

#[derive(Clone, Copy)]
struct Loud;

unsafe impl Allocator for Loud {
    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        println!("allocate {}", size);
        Global.allocate(size, align)
    }

    fn allocate_zeroed(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        println!("allocate {} zeros", size);
        Global.allocate_zeroed(size, align)
    }

    unsafe fn deallocate(&self, block: *mut u8, size: usize, align: usize) {
        println!("deallocate {}", size);
        unsafe { Global.deallocate(block, size, align) }
    }

    unsafe fn reallocate(
        &self,
        block: *mut u8,
        size: usize,
        new_size: usize,
        align: usize,
    ) -> Result<*mut u8, AllocError> {
        println!("grow {} to {}", size, new_size);
        unsafe { Global.reallocate(block, size, new_size, align) }
    }
}

fn main() {
    let _unused: Vec<u64, Loud> = Vec::new_in(Loud);

    let mut numbers: Vec<u64, Loud> = Vec::new_in(Loud);
    for number in 0..5 {
        numbers.push(number);
    }
    numbers.clear();
    numbers.shrink_to_fit();
    println!("capacity {}", numbers.capacity());
}
