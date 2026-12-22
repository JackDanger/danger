// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! The unstable sorts of items that fit in a word, at each length and with many ties.

use std::cell::Cell;

fn next(state: &mut u32) -> u32 {
    *state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
    *state >> 8
}

fn numbers(len: usize, kinds: u32, state: &mut u32) -> Vec<u32> {
    (0..len).map(|_| next(state) % kinds).collect()
}

fn sorts(items: &[u32]) -> bool {
    let mut expected = items.to_vec();
    expected.sort();

    let mut words: Vec<u64> = items.iter().map(|item| *item as u64).collect();
    words.sort_unstable();
    let mut boxes: Vec<Box<u32>> = items.iter().map(|item| Box::new(*item)).collect();
    boxes.sort_unstable_by(|left, right| right.cmp(left));
    boxes.reverse();

    (0..items.len()).all(|index| words[index] == expected[index] as u64 && *boxes[index] == expected[index])
}

fn comparisons(mut items: Vec<u32>) -> usize {
    let calls = Cell::new(0);
    items.sort_unstable_by(|left, right| {
        calls.set(calls.get() + 1);
        left.cmp(right)
    });
    calls.get()
}

fn main() {
    let mut state = 1;
    let mut wrong = 0;
    for len in 0..=200 {
        for kinds in [1, 2, 3, 10, 1 << 20] {
            for _ in 0..4 {
                wrong += !sorts(&numbers(len, kinds, &mut state)) as u32;
            }
        }
    }
    println!("{wrong}");

    let len = 20_000;
    println!("{}", comparisons(numbers(len, 4, &mut state)) < 8 * len);
    println!("{}", comparisons((0..len as u32).rev().collect()) < len);

    let mut units = [(); 50];
    units.sort_unstable();
    println!("{}", units.len());
}
