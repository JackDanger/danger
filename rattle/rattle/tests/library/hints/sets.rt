// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the operations on two sets say of their length.

#![dialect(Rust)]

use std::collections::{BTreeSet, HashSet};

/// The hint before each item, and after the last.
fn show<I: Iterator>(name: &str, mut items: I) {
    print!("{name}:");
    loop {
        print!(" {:?}", items.size_hint());
        if items.next().is_none() {
            break;
        }
    }
    println!(" {:?}", items.size_hint());
}

fn ordered_sets() {
    let pairs: [(&[u8], &[u8]); 3] = [
        (&[], &[]),
        (&[1, 3, 5], &[2, 3]),
        (&[2, 3], &[1, 3, 5, 7]),
    ];
    for (left, right) in pairs {
        let left: BTreeSet<u8> = left.iter().copied().collect();
        let right: BTreeSet<u8> = right.iter().copied().collect();
        show("union", left.union(&right));
        show("intersection", left.intersection(&right));
        show("difference", left.difference(&right));
        show("symmetric", left.symmetric_difference(&right));
    }
    let (few, many): (BTreeSet<u32>, BTreeSet<u32>) = ([3, 50, 200].into(), (0..100).collect());
    show("searched", few.intersection(&many));
    show("searched", many.intersection(&few));
    show("searched", few.difference(&many));
}

fn hashed_sets() {
    for (left, right) in [(0..0, 0..0), (0..5, 3..5), (0..2, 1..7), (0..3, 5..8)] {
        let (left, right): (HashSet<u8>, HashSet<u8>) = (left.collect(), right.collect());
        let first = [left.union(&right).size_hint(), left.intersection(&right).size_hint()];
        let second = [left.difference(&right).size_hint(), left.symmetric_difference(&right).size_hint()];
        println!("{first:?} {second:?}");
    }
}

fn main() {
    ordered_sets();
    hashed_sets();
}
