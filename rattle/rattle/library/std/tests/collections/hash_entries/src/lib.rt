// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what a hash map's entries and stored keys promise.

#![total]

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};

pub fn is_replaced(set: &mut HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    set.replace(key);
    set.get(&key).is_some()
}

pub fn is_taken(map: &mut HashMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ true }
{
    map.remove_entry(&key);
    !map.contains_key(&key)
}

pub fn written(map: &mut HashMap<u32, u8>, key: u32) -> u8
    ensures { result ≡ 7 }
{
    *map.entry(key).insert_entry(7).get()
}

pub fn modified(map: &mut HashMap<u32, u8>, key: u32) -> u8
    ensures { result ≡ 3 }
{
    let entry = map.entry(key).and_modify(
        |value: &mut u8|
            ensures { value.new ≡ 3 }
        { *value = 3 },
    );
    *entry.or_insert(3)
}

pub fn is_removed(map: &mut HashMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ true }
{
    match map.entry(key) {
        Entry::Occupied(entry) => {
            entry.remove();
        }
        Entry::Vacant(entry) => {
            entry.into_key();
            return true;
        }
    }
    !map.contains_key(&key)
}

/// An entry's variant says whether the key is there, and dropping it changes nothing.
pub fn only_looks(map: &mut HashMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ true }
{
    let is_occupied = matches!(map.entry(key), Entry::Occupied(_));
    is_occupied == map.contains_key(&key)
}
