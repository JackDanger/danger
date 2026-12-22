// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Keys that crowd a few homes spill past their windows, and are pending each time that the table grows.
#![dialect(Rust)]

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

/// It keeps these bits of a key.
struct Masked {
    mask: u64,
    hash: u64,
}

impl BuildHasher for Masked {
    type Hasher = Masked;

    fn build_hasher(&self) -> Masked {
        Masked {
            mask: self.mask,
            hash: 0,
        }
    }
}

impl Hasher for Masked {
    fn write(&mut self, _bytes: &[u8]) {}

    fn write_u64(&mut self, key: u64) {
        self.hash = key & self.mask;
    }

    fn finish(&self) -> u64 {
        // So with no bits, each key's home is the last, whose window has one slot.
        !self.hash
    }
}

fn key(number: u64) -> u64 {
    number.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

/// It has just the numbers from `first` up to `end`.
fn check(map: &HashMap<u64, u64, Masked>, first: u64, end: u64) {
    assert_eq!(map.iter().filter(|(own, number)| **own == key(**number)).count() as u64, end - first);
    for number in 0..end + 20 {
        assert_eq!(map.contains_key(&key(number)), first <= number && number < end);
    }
}

/// These tables are full and have many marks, so each removal lowers their capacity, but not their size.
fn shrink_marked(left: u64, least: usize) {
    let mut map = HashMap::with_hasher(Masked {
        mask: 0x7f,
        hash: 0,
    });
    let mut set = HashSet::with_hasher(Masked {
        mask: 0x7f,
        hash: 0,
    });
    for number in 0..224 {
        map.insert(key(number), number);
        set.insert(key(number));
    }
    for number in left..224 {
        map.remove(&key(number));
        set.remove(&key(number));
    }

    map.shrink_to(least);
    set.shrink_to(least);
    check(&map, 0, left);

    // Once a table is cleared, its capacity shows its size.
    let needed = least.max(map.len());
    map.clear();
    set.clear();
    assert!(needed <= map.capacity() && map.capacity() <= 2 * needed);
    assert!(needed <= set.capacity() && set.capacity() <= 2 * needed);
}

fn main() {
    shrink_marked(20, 0);
    shrink_marked(3, 0);
    shrink_marked(20, 50);

    for mask in [0, 3, 0xff << 56, !0x3f, !0] {
        for size in [4, 16, 17, 28, 29, 200] {
            let mut map = HashMap::with_hasher(Masked { mask, hash: 0 });
            for number in 0..size {
                map.insert(key(number), number);
            }
            check(&map, 0, size);

            // A key that is put back makes no new mark.
            let capacity = map.capacity();
            for number in (0..4 * size).map(|turn| turn % size) {
                map.remove(&key(number));
                map.insert(key(number), number);
            }
            assert!(mask != !0 || map.capacity() == capacity);

            // Marks pile up as keys come and go, but the capacity stays bounded.
            for number in 0..8 * size {
                assert_eq!(map.remove(&key(number)), Some(number));
                map.insert(key(number + size), number + size);
            }
            check(&map, 8 * size, 9 * size);
            assert!(map.capacity() <= 4 * map.len());

            map.reserve(3000);
            check(&map, 8 * size, 9 * size);
            map.shrink_to_fit();
            check(&map, 8 * size, 9 * size);
        }
    }
}
