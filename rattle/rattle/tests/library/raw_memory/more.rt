// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::{iter, ptr};

fn double(x: u32) -> u32 {
    x * 2
}

fn triple(x: u32) -> u32 {
    x * 3
}

fn main() {
    let (f, g): (fn(u32) -> u32, fn(u32) -> u32) = (double, triple);
    println!("{} {}", ptr::fn_addr_eq(f, f), ptr::fn_addr_eq(f, g));
    let mut place = 5;
    unsafe { *ptr::from_mut(&mut place) += 1 };
    println!("{place}");

    println!("{:?}", iter::chain([1, 2], vec![3]).collect::<Vec<_>>());
    for (a, b) in [(0u8, 0), (127, 0), (128, 0), (0, 128), (0, 129), (255, 128), (255, 127), (3, 10)] {
        print!("{:?} ", a.checked_signed_diff(b));
    }
    println!("{:?} {:?}", u64::MAX.checked_signed_diff(0), usize::MAX.checked_signed_diff(usize::MAX - 1));
}
