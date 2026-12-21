// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk that lends a map's values gives each entry once, in order from either end, however deep the tree is.

#![dialect(Rust)]

use std::collections::{BTreeMap, BTreeSet};

/// Every `period`th step is from the back.
fn is_walked<'a>(
    mut entries: impl DoubleEndedIterator<Item = (&'a u64, &'a mut u64)>,
    mut low: u64,
    mut high: u64,
    period: u64,
) -> bool {
    let mut step = 0;
    while low < high {
        step += 1;
        let (entry, expected) = if step % period == 0 {
            high -= 1;
            (entries.next_back(), high)
        } else {
            low += 1;
            (entries.next(), low - 1)
        };
        match entry {
            Some((key, value)) if *key == expected => *value += 1,
            _ => return false,
        }
    }
    entries.next().is_none() && entries.next_back().is_none()
}

fn walks(len: u64) -> bool {
    let mut map: BTreeMap<u64, u64> = (0..len).map(|key| (key, 0)).collect();
    let periods = [1, 2, 3, 70, u64::MAX];
    periods.iter().all(|&period| {
        is_walked(map.iter_mut(), 0, len, period)
            && is_walked(
                map.range_mut(len / 3..len - len / 5),
                len / 3,
                len - len / 5,
                period,
            )
    }) && map.values().sum::<u64>() == 5 * (len + len - len / 5 - len / 3)
}

fn operates(len: u64) -> bool {
    let twos: BTreeSet<u64> = (0..len).map(|it| it * 2).collect();
    let threes: BTreeSet<u64> = (0..len).map(|it| it * 3).collect();
    let both = &twos & &threes;
    both.iter().copied().eq((0..len * 2).step_by(6))
        && (&twos | &threes).len() + both.len() == twos.len() + threes.len()
        && &(&twos - &threes) | &both == twos
        && &twos ^ &threes == &(&twos | &threes) - &both
}

fn main() -> u8 {
    let lens = [0, 1, 63, 64, 100, 4095, 4096, 5000, 270_000];
    u8::from(!lens.iter().all(|&len| walks(len) && operates(len)))
}
