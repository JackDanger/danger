// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::iter::repeat;

const FAR: usize = 1 << 40;

// These would not end if they went item by item.
fn main() {
    let mut fused = (0..FAR).fuse();
    println!("{:?} {:?} {:?} {:?}", fused.nth(FAR - 2), fused.next(), fused.nth(5), fused.next());
    println!("{} {:?} {:?}", (0..FAR).fuse().count(), (0..FAR).fuse().last(), (0..0).fuse().last());
    println!("{} {:?}", fused.clone().count(), fused.last());

    let mut peeking = (0..FAR).peekable();
    println!("{:?} {:?} {:?}", peeking.nth(0), peeking.peek().copied(), peeking.nth(0));
    println!("{:?} {:?} {:?}", peeking.peek().copied(), peeking.nth(FAR / 2), peeking.nth(FAR));
    println!("{:?} {:?}", peeking.peek().copied(), peeking.nth(3));

    println!("{:?}", repeat(String::from("a")).nth(FAR));
}
