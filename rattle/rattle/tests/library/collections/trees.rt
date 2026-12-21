// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random steps on maps of up to three levels.

#![dialect(Rust)]

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::ops::Bound::{self, Excluded, Included, Unbounded};

struct Random(u64);

impl Random {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % bound
    }

    fn end(&mut self, key: u64) -> Bound<u64> {
        match self.below(9) {
            0 => Unbounded,
            1..=4 => Included(key),
            _ => Excluded(key),
        }
    }
}

struct Digest(u64);

impl Digest {
    fn add(&mut self, value: Option<u64>) {
        self.0 = self.0.wrapping_mul(1_000_003).wrapping_add(value.unwrap_or(77));
    }

    /// Takes items from both ends, in runs.
    fn drain<I: DoubleEndedIterator<Item = u64>>(&mut self, random: &mut Random, mut items: I) {
        let (period, mut is_front) = (1 + random.below(400), random.below(2) == 0);
        while let Some(item) = if is_front { items.next() } else { items.next_back() } {
            self.add(Some(item));
            is_front ^= random.below(period) == 0;
        }
        self.add(items.next());
        self.add(items.next_back());
    }
}

fn bump(entry: (&u64, &mut u64)) -> u64 {
    *entry.1 += 1;
    *entry.0 ^ *entry.1
}

fn small_step(map: &mut BTreeMap<u64, u64>, choice: u64, key: u64) -> Option<u64> {
    match choice {
        0 => map.pop_first().map(|it| it.0),
        1 => map.pop_last().map(|it| it.0),
        2 => map.first_entry().map(|it| it.remove()),
        3 => map.last_entry().map(|it| it.remove()),
        4 | 5 => map.remove(&key),
        6 | 7 => match map.entry(key) {
            Entry::Occupied(entry) => Some(entry.remove()),
            Entry::Vacant(_) => None,
        },
        8 => map.get_mut(&key).map(|value| bump((&key, value))),
        9 => map.range(..key).next_back().map(|it| *it.0),
        _ if choice % 2 == 0 => map.insert(key, choice),
        _ => Some(*map.entry(key).or_insert(key)),
    }
}

fn large_step(map: &mut BTreeMap<u64, u64>, random: &mut Random, digest: &mut Digest, keys: u64) {
    let (start, spread) = (random.below(keys), 1 + random.below(keys));
    let end = start + 1 + random.below(spread);
    let range = (random.end(start), random.end(end));
    match random.below(8) {
        0 | 1 => digest.drain(random, map.range(range).map(|it| *it.0 ^ *it.1)),
        2 | 3 => digest.drain(random, map.range_mut(range).map(bump)),
        4 => digest.drain(random, map.iter_mut().map(bump)),
        5 => {
            *map = map.iter().chain(map.range(range)).map(|it| (*it.0, random.below(9))).collect();
            digest.drain(random, map.clone().into_keys());
        }
        6 => {
            let mut lower = map.clone();
            let mut upper = lower.split_off(&start);
            digest.add(Some(upper.len() as u64));
            digest.add(Some(lower.cmp(map) as u64));
            for choice in 0..12 {
                digest.add(small_step(&mut lower, choice, start));
                digest.add(small_step(&mut upper, choice, start));
            }
            lower.append(&mut upper);
            *map = lower;
        }
        _ => {
            let (mut copy, period) = (map.clone(), 1 + random.below(300));
            digest.add(Some((copy == *map) as u64));
            copy.retain(|key, _| *key < start || *key > end || *key % period == 0);
            digest.add(Some(copy.len() as u64));
            for choice in 0..200 {
                digest.add(small_step(&mut copy, choice % 12, random.below(keys)));
            }
            digest.drain(random, copy.keys().copied());
        }
    }
}

/// The map grows and shrinks in turn.
fn run(keys: u64, steps: u64, period: u64) {
    let mut map: BTreeMap<u64, u64> = (0..keys / 2).map(|it| (it * 2, it)).collect();
    let (mut random, mut digest) = (Random(keys), Digest(0));
    for choices in [80, 11, 40, 10] {
        for _ in 0..steps {
            digest.add(small_step(&mut map, random.below(choices), random.below(keys)));
            if random.below(period) == 0 {
                large_step(&mut map, &mut random, &mut digest, keys);
            }
        }
        println!("{} {}", map.len(), digest.0);
    }
}

fn main() {
    run(100, 500, 20);
    run(600, 1000, 40);
    run(9000, 600, 100);
}
