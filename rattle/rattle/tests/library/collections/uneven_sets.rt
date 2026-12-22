// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Which set's keys an operation gives shows which one it walks.

use std::collections::HashSet;
use std::ptr;

fn is_from(set: &HashSet<u32>, key: &u32) -> bool {
    match set.get(key) {
        Some(own) => ptr::eq(own, key),
        None => false,
    }
}

fn main() {
    let large: HashSet<u32> = (0..100).collect();
    let small: HashSet<u32> = (98..101).collect();

    for (left, right) in [(&large, &small), (&small, &large)] {
        let in_both = left.intersection(right).filter(|key| is_from(&small, key)).count();
        let in_either = left.union(right).filter(|key| is_from(&small, key)).count();
        println!("{in_both} {in_either} {} {}", left.union(right).count(), left.is_subset(right));
    }
}
