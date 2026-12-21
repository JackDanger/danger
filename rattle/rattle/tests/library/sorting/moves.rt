// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! The unstable sorts move items of any size, and neither lose nor repeat one.

use std::cell::Cell;

struct Counted<'a> {
    key: Box<u32>,
    drops: &'a Cell<usize>,
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

fn keys(len: usize, kinds: u32) -> Vec<u32> {
    let mut state = len as u32;
    let mut next = || {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (state >> 8) % kinds
    };
    (0..len).map(|_| next()).collect()
}

fn owners_are_kept(len: usize, kinds: u32) -> bool {
    let (drops, mut expected) = (Cell::new(0), keys(len, kinds));
    let mut items: Vec<Counted> = expected
        .iter()
        .map(|key| Counted {
            key: Box::new(*key),
            drops: &drops,
        })
        .collect();
    expected.sort();

    items.select_nth_unstable_by_key(len / 2, |item| *item.key);
    let selects = *items[len / 2].key == expected[len / 2];
    items.sort_unstable_by_key(|item| *item.key);
    let sorts = items
        .iter()
        .map(|item| *item.key)
        .eq(expected.iter().copied());
    let none_dropped = drops.get() == 0;
    drop(items);
    selects && sorts && none_dropped && drops.get() == len
}

fn arrays_are_whole<const N: usize>(len: usize) -> bool {
    let mut expected = keys(len, 256);
    let mut items: Vec<[u8; N]> = expected.iter().map(|key| [*key as u8; N]).collect();
    expected.sort();
    items.sort_unstable_by_key(|item| item[N - 1]);
    items
        .iter()
        .zip(&expected)
        .all(|(item, key)| *item == [*key as u8; N])
}

fn main() {
    for kinds in [1, 2, 7, 1_000_000] {
        println!("{}", (1..70).chain([500]).all(|len| owners_are_kept(len, kinds)));
    }
    println!("{} {} {}", arrays_are_whole::<1>(300), arrays_are_whole::<3>(300), arrays_are_whole::<17>(300));
    println!("{} {}", arrays_are_whole::<200>(300), arrays_are_whole::<5_000>(300));

    let (mut units, mut calls) = (vec![(); 100], 0);
    units.sort_unstable_by_key(|_| {
        calls += 1;
        calls % 3
    });
    println!("{}", units.len());
}
