// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its status follows only from the contracts of a `BTreeMap`'s entries.

#![total]

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

fn taken(map: &mut BTreeMap<u32, u8>) -> u8
    requires { map.old ≡ [ (3, 40) ] }
    ensures { (result ≡ 40) × (map.new ≡ []) }
{
    match map.entry(3) {
        Entry::Occupied(entry) => return entry.remove(),
        Entry::Vacant(_) => return 0,
    }
}

fn read(map: &mut BTreeMap<u32, u8>) -> u8
    requires { map.old ≡ [ (3, 40) ] }
    ensures { (result ≡ 40) × (map.new ≡ map.old) }
{
    match map.entry(3) {
        Entry::Occupied(entry) => return *entry.get(),
        Entry::Vacant(_) => return 0,
    }
}

fn grouped(groups: &mut BTreeMap<u32, Vec<u8>>, counts: &mut BTreeMap<u32, u64>, key: u32, item: u8) {
    groups.entry(key).or_default().push(item);
    groups.entry(key).or_insert(Vec::new()).push(item);
    let count = counts.entry(key).and_modify(|count| *count = count.saturating_add(1)).or_insert_with(|| 1);
    *count = count.saturating_add(1);
    if let Some(first) = groups.first_entry() {
        first.remove_entry();
    }
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let mut map: BTreeMap<u32, u8> = BTreeMap::new();
    let value = map.entry(3).or_insert(2);
    let first = *value;
    *value = 40;
    grouped(&mut BTreeMap::new(), &mut BTreeMap::new(), 1, first);
    if read(&mut map) == 40 { first + taken(&mut map) } else { 0 }
}
