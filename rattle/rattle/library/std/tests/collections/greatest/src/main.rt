// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A heap's contracts show that the greatest element comes out first.

#![total]

use std::collections::BinaryHeap;

fn greatest(first: u8, second: u8) -> u8
    ensures { first ≤ result × second ≤ result }
{
    let mut heap = BinaryHeap::new();
    heap.push(first);
    heap.push(second);
    let Some(top) = heap.pop() else { return 0 };
    top
}

#[partial]
fn peeked(first: u8, second: u8) -> u8
    ensures { first ≤ result × second ≤ result }
{
    let heap = BinaryHeap::<u8>::from([first, second]);
    *heap.peek().unwrap()
}

fn count(value: u8) -> usize
    ensures { result ≡ 1 }
{
    let mut heap = BinaryHeap::with_capacity(4);
    heap.push(value);
    heap.shrink_to_fit();
    heap.len()
}

fn main() -> u8
    ensures { 9 ≤ result }
{
    greatest(4, 9)
}
