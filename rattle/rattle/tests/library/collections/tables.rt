// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};

struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % limit
    }
}

/// A tree takes the same random steps, and has to give the same answers.
fn steps(keys: u64, count: u64) {
    let mut random = Random(keys);
    let mut map: HashMap<u64, u64> = HashMap::new();
    let mut tree: BTreeMap<u64, u64> = BTreeMap::new();
    for step in 0..count {
        let key = random.below(keys);
        match random.below(100) {
            0..=39 => assert_eq!(map.insert(key, step), tree.insert(key, step)),
            40..=74 => assert_eq!(map.remove(&key), tree.remove(&key)),
            75..=84 => match map.entry(key) {
                Entry::Occupied(entry) => assert_eq!(Some(entry.remove()), tree.remove(&key)),
                Entry::Vacant(entry) => assert_eq!(tree.insert(key, *entry.insert(step)), None),
            },
            85 => map.shrink_to_fit(),
            86 => map.reserve(key as usize),
            _ => assert_eq!(map.get(&key).copied(), tree.get(&key).copied()),
        }
        assert!(map.len() == tree.len() && map.len() <= map.capacity());
    }

    map.retain(|key, _| *key % 3 != 0);
    let lent: Vec<u64> = map.values().copied().collect();
    let changed: Vec<u64> = map.values_mut().map(|value| *value).collect();
    let owned: Vec<u64> = map.into_values().collect();
    println!("{} {} {}", lent == changed && lent == owned, lent.len(), lent.iter().sum::<u64>());
}

fn main() {
    steps(9, 100);
    steps(60, 300);

    // Removed slots are reused, so this doesn't grow.
    let mut window: HashSet<u64> = HashSet::new();
    for key in 0..300 {
        window.insert(key + 13);
        window.remove(&key);
    }
    println!("{} {}", window.len(), window.capacity() <= 56);

    let mut roomy: HashSet<u64> = HashSet::with_capacity(28);
    let capacity = roomy.capacity();
    roomy.extend(0..28);
    roomy.clear();
    println!("{} {}", roomy.capacity() == capacity, roomy.contains(&3));
}
