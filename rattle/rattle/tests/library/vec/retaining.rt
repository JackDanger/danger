// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `retain` and `dedup`: what is kept, which calls are made, and in which order the rest is dropped.

use std::collections::{BinaryHeap, HashMap, HashSet};

struct Loud<const WORDS: usize>([u64; WORDS]);

impl<const WORDS: usize> Drop for Loud<WORDS> {
    fn drop(&mut self) {
        print!(" -{}", self.0[0]);
    }
}

fn sift<const WORDS: usize>(pattern: u32) {
    let mut items: Vec<Loud<WORDS>> = (0..6).map(|it| Loud([it; WORDS])).collect();
    print!("{WORDS} {pattern:06b}:");
    items.retain(|it| {
        print!(" ?{}", it.0[0]);
        pattern >> it.0[WORDS - 1] & 1 == 1
    });
    items.retain_mut(|it| {
        it.0[0] += 10;
        it.0[0] != 13
    });
    items.dedup_by(|next, kept| {
        print!(" {}={}", next.0[0], kept.0[0]);
        next.0[0] == kept.0[0] + 1
    });
    print!(" |");
    drop(items);
    println!();
}

fn main() {
    for pattern in [0, 0b111111, 0b111110, 0b011111, 0b101101, 0b110011] {
        sift::<1>(pattern);
        sift::<3>(pattern);
    }

    let mut runs = vec![1u8, 1, 2, 3, 3, 3, 1, 4, 4];
    runs.dedup();
    let mut units = vec![(); 5];
    let mut turn = 0;
    units.retain(|_| {
        turn += 1;
        turn % 2 == 1
    });
    println!("{runs:?} {}", units.len());

    for dropped in [0, 1, 57, 99, 100] {
        let mut heap: BinaryHeap<u32> = (0..100).map(|it| it * 37 % 100).collect();
        heap.retain(|it| *it != dropped && *it % 50 != 7);
        let sorted = heap.into_sorted_vec();
        println!("{dropped} {} {}", sorted.len(), sorted.is_sorted());
    }

    let mut map: HashMap<u32, u32> = (0..1000).map(|it| (it, it)).collect();
    let mut calls = 0;
    for divisor in [1, 2, 30, 7] {
        map.retain(|key, value| {
            calls += 1;
            *value += 1;
            key % divisor == 0
        });
        println!("{} {calls} {}", map.len(), map.values().sum::<u32>());
    }
    let mut set: HashSet<u32> = (0..40).collect();
    set.retain(|it| it % 16 == 15);
    set.insert(3);
    println!("{} {} {}", set.len(), set.contains(&31), set.contains(&30));
}
