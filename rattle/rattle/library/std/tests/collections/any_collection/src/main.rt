// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller can prove of a collection that it knows nothing about.

#![total]

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};

fn gone_from_map(map: &mut BTreeMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ false }
{
    map.remove(&key);
    map.contains_key(&key)
}

fn gone_from_set(set: &mut BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ false }
{
    set.remove(&key);
    set.contains(&key)
}

fn equal_maps(one: &BTreeMap<u32, u8>, other: &BTreeMap<u32, u8>) -> (usize, usize)
    ensures { result.0 ≡ result.1 }
{
    if !BTreeMap::eq(one, other) {
        return (0, 0);
    }
    (one.len(), other.len())
}

fn cloned_map(map: &BTreeMap<u32, u8>) -> BTreeMap<u32, u8>
    ensures { result ≡ map.now }
{
    map.clone()
}

fn cloned_set(set: &BTreeSet<u32>) -> BTreeSet<u32>
    ensures { result ≡ set.now }
{
    set.clone()
}

fn cloned_heap(heap: &BinaryHeap<u32>) -> BinaryHeap<u32>
    ensures { result ≡ heap.now }
{
    heap.clone()
}

fn in_empty_map(map: &HashMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ false }
{
    if !map.is_empty() {
        return false;
    }
    map.contains_key(&key)
}

fn in_empty_set(set: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ false }
{
    if set.len() > 0 {
        return false;
    }
    set.contains(&key)
}

#[never_panics]
fn add(set: &mut HashSet<u32>, key: u32) {
    set.insert(key);
}

fn main() -> u8 {
    let (mut map, mut set, mut heap) = (BTreeMap::new(), BTreeSet::new(), BinaryHeap::new());
    let mut hashed = HashSet::new();
    map.insert(1, 7);
    set.insert(1);
    heap.push(1);
    add(&mut hashed, 1);

    let are_same = equal_maps(&map, &cloned_map(&map)).0 == 1
        && cloned_set(&set) == set
        && cloned_heap(&heap).len() == 1;
    let is_found = gone_from_map(&mut map, 1)
        || gone_from_set(&mut set, 1)
        || in_empty_map(&HashMap::new(), 1)
        || in_empty_set(&hashed, 1);
    if are_same && !is_found { 0 } else { 1 }
}
