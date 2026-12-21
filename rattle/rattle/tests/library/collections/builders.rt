// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash, Hasher, RandomState};

#[derive(Default)]
struct Total(u64);

impl Hasher for Total {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 += byte as u64;
        }
    }
}

#[derive(Clone)]
struct StartingAt(u64);

impl BuildHasher for StartingAt {
    type Hasher = Total;

    fn build_hasher(&self) -> Total {
        Total(self.0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Key(u32);

type Set = HashSet<u32, BuildHasherDefault<Total>>;

fn exercise<S: BuildHasher>(mut map: HashMap<Key, u32, S>) {
    for number in 0..300 {
        *map.entry(Key(number % 200)).or_insert(0) += number;
    }
    map.retain(|key, _| key.0 % 7 == 0);
    map.shrink_to_fit();
    if let Entry::Occupied(entry) = map.entry(Key(14)) {
        print!("{} ", entry.remove());
    }
    print!("{} ", map.extract_if(|key, _| key.0 > 150).count());
    print!("{} {} {:?} ", map.len(), map[&Key(21)], map.get(&Key(14)));
    println!("{} {}", map.drain().count(), map.is_empty());
}

fn main() {
    exercise(HashMap::new());
    exercise(HashMap::with_hasher(StartingAt(5)));
    exercise(HashMap::with_capacity_and_hasher(8, RandomState::new()));
    exercise(HashMap::<_, _, BuildHasherDefault<DefaultHasher>>::default());

    let (low, high): (Set, Set) = ((0..4).collect(), (3..6).collect());
    println!("{:?} {} {}", &low & &high, low.union(&high).count(), low == low.clone());

    let set: HashSet<Key, _> = HashSet::with_hasher(StartingAt(100));
    println!("{}", set.hasher().hash_one(Key(258)));
    println!("{}", RandomState::new().hash_one(1) == RandomState::new().hash_one(1));
}
