// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::alloc::thin::{Allocator, Block};
use std::alloc::{Global, Layout, System};
use std::ptr::NonNull;

fn words(size: usize) -> Layout {
    Layout::from_size_align(size * 4, 4).unwrap()
}

fn fill<A: Allocator>(allocator: &A, count: usize) -> (usize, usize, usize) {
    let block = allocator.allocate_zeroed(words(count)).unwrap();
    let start = block.cast::<u32>().as_ptr();
    let mut sum = 0;
    unsafe {
        sum += *start.add(count - 1) as usize;
        for i in 0..count {
            *start.add(i) = i as u32;
        }
        let grown = allocator.grow(block.as_non_null_ptr(), words(count), words(2 * count)).unwrap();
        let moved = grown.cast::<u32>().as_ptr();
        for i in 0..count {
            sum += *moved.add(i) as usize;
        }
        allocator.deallocate(grown.as_non_null_ptr(), words(2 * count));
        (sum, block.len(), grown.len())
    }
}

fn main() {
    println!("{:?}", fill(&Global, 10));
    println!("{:?}", fill(&System, 100));
    println!("{:?}", fill(&&System, 3));

    let empty = System.allocate(Layout::from_size_align(0, 16).unwrap()).unwrap();
    println!("{} {}", empty.is_empty(), empty.as_mut_ptr() as usize);
    unsafe { System.deallocate(empty.as_non_null_ptr(), Layout::from_size_align(0, 16).unwrap()) };

    let mut byte = 7u8;
    let view = Block::from_raw_parts(NonNull::from(&mut byte), 1);
    println!("{} {}", view.len(), unsafe { *view.as_mut_ptr() });
}
