// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::BinaryHeap;
use std::collections::binary_heap::{Drain, PeekMut};

fn numbers(count: u32, seed: u32) -> impl Iterator<Item = u32> {
    (0..count).map(move |index| index.wrapping_add(seed).wrapping_mul(2_654_435_761) >> 22)
}

fn digest(heap: BinaryHeap<u32>) -> u32 {
    let sorted = heap.into_sorted_vec();
    assert!(sorted.is_sorted());
    sorted.iter().fold(0u32, |sum, value| sum.wrapping_mul(31).wrapping_add(*value))
}

fn main() {
    for (start, added) in [(0, 0), (0, 9), (1, 1), (300, 3), (300, 70), (5, 300)] {
        let mut extended: BinaryHeap<u32> = numbers(start, 1).collect();
        let mut appended = extended.clone();
        let mut other: BinaryHeap<u32> = numbers(added, 7).collect();
        extended.extend(numbers(added, 7));
        appended.append(&mut other);
        println!("{} {} {} {}", extended.len(), other.len(), digest(extended), digest(appended));
    }

    let mut heap: BinaryHeap<u32> = numbers(50, 3).collect();
    heap.extend(&[2000, 1]);
    heap.retain(|_| true);
    println!("{:?}", heap.peek_mut().map(|top| *top));
    *heap.peek_mut().unwrap() = 0;
    println!("{}", PeekMut::pop(heap.peek_mut().unwrap()));
    heap.retain(|value| value % 3 != 0);
    println!("{} {:?}", heap.len(), heap.peek());

    let capacity = heap.capacity();
    let mut drain: Drain<'_, u32> = heap.drain();
    drain.next();
    println!("{}", drain.len());
    drop(drain);
    println!("{} {}", heap.is_empty(), heap.capacity() == capacity);
}
