// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the heap's contracts don't say: that freed blocks are used again, even by another thread.

use core::ptr::{self, NonNull};
use std::alloc::{allocate, deallocate};

/// It is large, so that few blocks fill a page.
const SIZE: usize = 131072;

const COUNT: usize = 50;
const ROUNDS: usize = 12;

#[derive(Clone, Copy)]
struct Blocks([*mut u8; COUNT]);

unsafe impl Send for Blocks {}

fn free(blocks: Blocks) {
    let mut index = 0;
    while index < COUNT {
        unsafe { deallocate(NonNull::new_unchecked(blocks.0[index]), SIZE) };
        index += 1;
    }
}

/// One thread only allocates, and others only free. A new block is all zeros, and each gets a mark.
fn main() -> u8 {
    let mut blocks = Blocks([ptr::null_mut(); COUNT]);
    let mut reused = 0;

    let mut index = 0;
    while index < ROUNDS * COUNT {
        let block = allocate::<u8>(SIZE).as_ptr();
        unsafe {
            reused += *block.add(SIZE - 1) as usize;
            *block.add(SIZE - 1) = 1;
        }
        blocks.0[index % COUNT] = block;

        // An empty page goes back to the host, so the first ones each keep some blocks.
        if index < COUNT {
            allocate::<u8>(SIZE);
        }

        index += 1;
        if index % COUNT == 0 {
            std::thread::spawn(move || free(blocks)).join();
        }
    }
    if reused >= ROUNDS * COUNT / 2 { 0 } else { 1 }
}
