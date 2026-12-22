// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Counting {
    calls: AtomicUsize,
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        self.calls.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting { calls: AtomicUsize::new(0) };

fn main() {
    let before = COUNTING.calls.load(Ordering::Relaxed);
    let mut all = Vec::new();
    for i in 0..100u32 {
        all.push(i);
    }
    let zeroed = vec![0u64; 1000];
    let text = format!("{}-{}", all.iter().sum::<u32>(), zeroed.len());
    let after = COUNTING.calls.load(Ordering::Relaxed);
    println!("{text}");
    println!("{}", after > before);
    unsafe {
        let layout = Layout::from_size_align(24, 8).unwrap();
        let block = System.alloc_zeroed(layout);
        println!("{}", *block.add(23));
        *block = 5;
        let moved = System.realloc(block, layout, 48);
        *moved.add(40) = 7;
        println!("{} {}", *moved, *moved.add(40));
        System.dealloc(moved, Layout::from_size_align(48, 8).unwrap());
    }
}
