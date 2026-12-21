// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Arrays and hash tables skip the walk over their elements only if no drop does anything.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

struct Counted<'a>(&'a Cell<u32>);

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn let_go<T, const N: usize>(all: [T; N]) {
    drop(all);
}

fn main() {
    let drops = Cell::new(0);
    let_go([1u8; 9]);
    let_go([Counted(&drops), Counted(&drops), Counted(&drops)]);
    println!("{}", drops.replace(0));

    let mut counted = HashMap::new();
    let mut plain = HashMap::new();
    let mut keys = HashSet::new();
    for round in 0..2 {
        for key in 0..100u32 {
            counted.insert(key, Counted(&drops));
            plain.insert(key + round, key);
            keys.insert(key + round);
        }
        println!("{:?} {:?} {}", plain.get(&0), plain.get(&100), keys.contains(&100));

        let room = plain.capacity();
        counted.clear();
        plain.clear();
        keys.clear();
        println!("{} {} {} {}", drops.replace(0), counted.len(), plain.len(), keys.len());
        println!("{:?} {} {}", plain.get(&50), plain.iter().count(), plain.capacity() == room);
    }
}
