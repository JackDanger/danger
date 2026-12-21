// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What a hash map's clauses can't say, so a proof would miss it.

use core::hash::{Hash, Hasher};
use std::collections::HashMap;
use std::rc::Rc;

/// Every key has the same hash, and only its number is compared.
#[derive(Drop)]
struct Clash(u32, Rc<u8>);

impl PartialEq for Clash {
    fn eq(&self, other: &Clash) -> bool {
        self.0 == other.0
    }
}

impl Eq for Clash {}

impl Hash for Clash {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

fn main() {
    let owner = Rc::new(0);
    let key = |number: u32| Clash(number, Rc::clone(&owner));
    let alive = || Rc::strong_count(&owner) - 1;

    let mut map = HashMap::new();
    for number in 0..3000 {
        map.insert(key(number % 2000), ());
    }
    assert_eq!(alive(), 2000);
    map.remove(&key(7));
    assert_eq!(alive(), 1999);
    map.retain(|it: &Clash, _value: &mut ()| it.0 < 100);
    assert_eq!(alive(), 99);
    assert_eq!(map.into_iter().count(), 99);
    assert_eq!(alive(), 0);

    let first = HashMap::from([(key(1), 1), (Clash(1, Rc::new(0)), 2)]);
    assert_eq!(alive(), 1);
    drop(first);

    let mut map: HashMap<u8, u8> = HashMap::from_iter([(1, 1), (2, 2), (1, 3)]);
    assert_eq!((map.len(), map[&1]), (2, 3));
    assert!(map.try_reserve(100).is_ok() && map.capacity() >= 102);
    map.reserve(1000);
    assert!(map.capacity() >= 1002);
}
