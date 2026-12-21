// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its status follows only from the contracts of `BTreeMap` and `BTreeSet`.

#![total]

use std::collections::{BTreeMap, BTreeSet};

fn map() -> u8
    ensures { result ≡ 40 }
{
    let mut map: BTreeMap<u32, u8> = BTreeMap::new();
    map.insert(2, 7);
    map.insert(1, 40);
    map.remove(&2);
    if map.contains_key(&2) || map.len() != 1 {
        return 0;
    }
    match map.get(&1) {
        Some(value) => *value,
        None => 0,
    }
}

/// It needs nothing of its map, even after methods that have no contract.
#[partial]
fn finds_what_it_has(map: &mut BTreeMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ true }
{
    *map.entry(3).or_insert(0) = 1;
    for value in map.values_mut() {
        *value = 2;
    }
    map.pop_first();

    let is_there = map.contains_key(&key);
    let Some(_) = map.remove(&key) else { return !is_there };
    is_there
}

fn set() -> u8
    ensures { result ≡ 2 }
{
    let mut set: BTreeSet<u32> = BTreeSet::new();
    let first = set.insert(5);
    let again = set.insert(5);
    if first && !again { 2 } else { 0 }
}

/// Either the key is there, or the map is as it was.
fn puts_or_leaves(map: &mut BTreeMap<u32, u8>, key: u32, value: u8) -> bool
    ensures { result ≡ true }
{
    let (len, was_there) = (map.len(), map.contains_key(&key));
    match map.try_put(key, value) {
        Ok(old) => old.is_some() == was_there,
        Err(entry) => entry.0 == key && entry.1 == value && map.len() == len && !was_there,
    }
}

fn puts_or_leaves_key(set: &mut BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    let was_there = set.contains(&key);
    match set.try_put(key) {
        Ok(is_new) => is_new != was_there,
        Err(back) => back == key && !was_there && !set.contains(&key),
    }
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    map() + set()
}
