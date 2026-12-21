// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code passes on impls whose laws come from its bounds' supertraits.

use core::cmp::Reverse;
use core::hash::Hash;
use std::collections::{BinaryHeap, HashMap, HashSet};

fn has<K: Eq + Hash>(map: &HashMap<K, u8>, key: &K) -> bool {
    map.contains_key(key)
}

fn add_pair<K: Hash + Eq + Drop>(set: &mut HashSet<(K, u32)>, key: K) -> bool {
    set.insert((key, 1))
}

fn push_least<T: Ord>(heap: &mut BinaryHeap<Reverse<T>>, value: T) {
    heap.push(Reverse(value));
}

fn main() -> u8 {
    let mut map = HashMap::new();
    map.insert(7u8, 1);
    push_least(&mut BinaryHeap::new(), 7u8);
    (has(&map, &7) && add_pair(&mut HashSet::new(), 7u8) && map == map.clone()) as u8
}
