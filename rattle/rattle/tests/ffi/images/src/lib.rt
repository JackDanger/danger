// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library that is joined to each kind of image.

use std::alloc::Heap;
use std::thread;

#[global_allocator]
static HEAP: Heap = Heap;

/// It needs the heap and a thread.
#[unsafe(no_mangle)]
pub extern "C" fn sum_of_squares(count: u64) -> u64 {
    let squares: Vec<u64> = (1..count + 1).map(|it| it * it).collect();
    thread::spawn(move || squares.iter().sum::<u64>()).join()
}
