// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// `replace` hashes its key once, and stores it whether or not an equal one was there.

use std::cell::Cell;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

struct Key {
    id: u32,
    round: u32,
    hashed: Rc<Cell<u32>>,
}

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        self.id == other.id
    }
}

impl Eq for Key {}

impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hashed.set(self.hashed.get() + 1);
        (self.id % 3).hash(state);
    }
}

fn main() {
    let hashed = Rc::new(Cell::new(0));
    let key = |id: u32, round: u32| Key {
        id,
        round,
        hashed: Rc::clone(&hashed),
    };

    let mut set = HashSet::new();
    for round in 0..3 {
        for id in 0..40 {
            let old = set.replace(key(id, round));
            if id % 13 == 0 {
                println!("{:?} {}", old.map(|old| old.round), set.len());
            }
        }
    }
    println!("{} alive", Rc::strong_count(&hashed) - 1);

    set.reserve(8);
    hashed.set(0);
    set.replace(key(3, 7));
    set.replace(key(40, 7));
    println!("{} hashes", hashed.get());
    println!("{:?}", set.get(&key(3, 0)).map(|own| own.round));
    println!("{:?}", set.take(&key(40, 0)).map(|own| own.round));
}
