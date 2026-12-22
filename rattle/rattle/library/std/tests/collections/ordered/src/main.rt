// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drives `BTreeMap`, `BTreeSet` and `VecDeque`, and sums up what they answer. Don't regenerate the sums with them.

#![dialect(Rust)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

struct Run {
    state: u64,
    sum: u64,
}

impl Run {
    fn new() -> Run {
        Run { state: 1, sum: 0 }
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.state >> 33) % limit
    }

    fn note(&mut self, value: u64) {
        self.sum = self.sum.wrapping_mul(1099511628211).wrapping_add(value).wrapping_add(1);
    }

    fn note_option(&mut self, value: Option<u64>) {
        match value {
            Some(value) => self.note(value + 1),
            None => self.note(0),
        }
    }
}

/// Keys that are equal can differ in their tags. Each owns memory.
struct Key {
    order: Box<u64>,
    tag: u64,
}

impl Key {
    fn new(order: u64, tag: u64) -> Key {
        Key { order: Box::new(order), tag }
    }
}

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        *self.order == *other.order
    }
}

impl Eq for Key {}

impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Key) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Key {
    fn cmp(&self, other: &Key) -> Ordering {
        if *self.order < *other.order {
            Ordering::Less
        } else if *self.order == *other.order {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

fn unboxed(value: Option<Box<u64>>) -> Option<u64> {
    match value {
        Some(value) => Some(*value),
        None => None,
    }
}

fn maps() -> u64 {
    let mut run = Run::new();
    let mut map: BTreeMap<Key, Box<u64>> = BTreeMap::new();
    for step in 0..3000u64 {
        let key = Key::new(run.below(400), step);
        // The map grows, and then shrinks.
        let (insert, remove) = if step < 1000 { (50, 60) } else { (1, 90) };
        match run.below(100) {
            roll if roll < insert => run.note_option(unboxed(map.insert(key, Box::new(step)))),
            roll if roll < remove => run.note_option(unboxed(map.remove(&key))),
            roll if roll < 96 => match map.get(&key) {
                Some(value) => run.note(**value),
                None => run.note(map.contains_key(&key) as u64),
            },
            96 | 97 => {
                let mut below = map.range(..key);
                while let Some((last, value)) = below.next_back() {
                    run.note(last.tag + **value);
                    if let Some((first, value)) = below.next() {
                        run.note(first.tag + **value);
                    }
                }
            }
            _ => {
                for key in map.keys() {
                    run.note(*key.order + key.tag);
                }
                for value in map.values() {
                    run.note(**value);
                }
            }
        }
        run.note(map.len() as u64);
    }

    for order in 0..400 {
        run.note_option(unboxed(map.remove(&Key::new(order, 0))));
    }
    run.note(map.range(..Key::new(1, 0)).count() as u64);
    for order in (0..200).rev() {
        map.insert(Key::new(order, order), Box::new(order));
    }
    for (key, value) in map.range(..Key::new(150, 0)) {
        run.note(key.tag + **value);
    }
    run.sum
}

fn sets() -> u64 {
    let mut run = Run::new();
    let mut set = BTreeSet::new();
    for step in 0..400u64 {
        let key = Key::new(run.below(30), step);
        match run.below(5) {
            0 | 1 => run.note(set.insert(key) as u64),
            2 => run.note(set.remove(&key) as u64),
            3 => run.note(set.contains(&key) as u64),
            _ => {
                for key in &set {
                    run.note(*key.order + key.tag);
                }
            }
        }
        run.note(set.len() as u64);
    }

    let mut other: BTreeSet<Key> = set.iter().map(|key| Key::new(*key.order, 0)).collect();
    run.note((set == other) as u64);
    other.extend((25..235).map(|order| Key::new(order, 1)));
    run.note((set == other) as u64);
    for key in other {
        run.note(*key.order + key.tag);
    }

    // Some keys are still in the iterator when it is dropped.
    let mut keys = set.into_iter();
    if let Some(key) = keys.next() {
        run.note(key.tag);
    }
    run.sum
}

fn finds_strings() -> bool {
    let mut map = BTreeMap::new();
    for word in ["b", "ab", "", "a"] {
        map.insert(String::from(word), word.len());
    }
    let words: Vec<&str> = map.keys().map(|word| word.as_str()).collect();
    words == ["", "a", "ab", "b"] && map.get("ab") == Some(&2) && !map.contains_key("c") && map.remove("") == Some(0)
}

fn queues() -> u64 {
    let mut run = Run::new();
    let mut queue: VecDeque<Box<u64>> = (0..5).map(|value| Box::new(value)).collect();
    for step in 0..300u64 {
        if run.below(5) < 2 {
            queue.push_back(Box::new(step));
        } else {
            run.note_option(unboxed(queue.pop_front()));
        }
        run.note(2 * queue.len() as u64 + queue.is_empty() as u64);
    }
    run.sum
}

fn main() -> u8 {
    if maps() != 5581707988814491536 {
        return 1;
    }
    if sets() != 13427958473126182470 {
        return 2;
    }
    if queues() != 16358871643013430999 {
        return 3;
    }
    if !finds_strings() {
        return 4;
    }
    0
}
