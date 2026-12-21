// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks of medium size that are asked for as zeros are zeros, wherever they come from.

use std::thread;
use std::vec::Zeroable;

const SIZES: [usize; 7] = [8193, 9000, 20000, 40000, 70000, 140000, 250000];
const COUNT: usize = 40;

/// It checks them, and leaves them dirty.
fn take(size: usize) -> Vec<Vec<u8>> {
    let mut blocks = Vec::new();
    for _ in 0..COUNT {
        let mut block = Vec::<u8>::zeroed(size);
        assert!(block.iter().all(|byte| *byte == 0));
        block.fill(0xff);
        blocks.push(block);
    }
    blocks
}

fn main() {
    for size in SIZES {
        let first = take(size);
        drop(first);

        let reused = take(size);
        thread::join(move || drop(reused), || ());

        let mut freed_elsewhere = take(size);
        freed_elsewhere.truncate(COUNT / 2);
        heap::trim();

        let trimmed = take(size);
        drop(freed_elsewhere);
        drop(trimmed);
        heap::trim();
    }

    // Their pages and segments now serve other sizes.
    for size in SIZES.iter().rev() {
        drop(take(*size));
    }

    // An ended thread's pages come to the next one.
    let (left, ()) = thread::join(|| take(40000), || ());
    drop(left);
    thread::join(|| drop(take(40000)), || ());
}
