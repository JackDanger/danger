// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drives `BinaryHeap`, and sums up what it answers. Don't regenerate the sums with this library.

#![dialect(Rust)]

use core::cmp::Ordering;
use std::collections::BinaryHeap;

/// Tasks that are equal can differ in their tags. Each owns memory.
struct Task {
    order: Box<u64>,
    tag: u64,
}

impl PartialEq for Task {
    fn eq(&self, other: &Task) -> bool {
        *self.order == *other.order
    }
}

impl Eq for Task {}

impl PartialOrd for Task {
    fn partial_cmp(&self, other: &Task) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Task {
    fn cmp(&self, other: &Task) -> Ordering {
        (*self.order).cmp(&*other.order)
    }
}

/// Pushes and pops at random, mostly pushing in the first half, and drops what is left.
fn sum_of_tags(orders: u64) -> u64 {
    let mut heap = BinaryHeap::new();
    let (mut state, mut sum) = (1u64, 0u64);
    for step in 0..400u64 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let random = state >> 33;
        if (random % 4 != 0) == (step < 170 || step >= 390) {
            heap.push(Task { order: Box::new(random / 4 % orders), tag: step });
        } else {
            let tag = heap.pop().map_or(0, |task| task.tag + 1);
            sum = sum.wrapping_mul(1099511628211).wrapping_add(tag);
        }
    }
    sum
}

fn main() -> u8 {
    if sum_of_tags(1) != 5744827490770332338 {
        return 1;
    }
    if sum_of_tags(7) != 5994582199448712783 {
        return 2;
    }
    if sum_of_tags(1000) != 5693895162633135034 {
        return 3;
    }
    0
}
