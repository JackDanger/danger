// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its claims follow only from the contracts of the hash collections.

#![total]

use std::collections::{HashMap, HashSet};

fn in_a_map(one: u32, other: u32) -> u8
    requires { one ≢ other }
    ensures { result ≡ 42 }
{
    let mut map = HashMap::new();
    map.insert(one, 7u8);
    map.insert(other, 42);
    map.remove(&one);

    let has_one = map.contains_key(&one);
    match map.get(&other) {
        Some(value) if !has_one => *value,
        _ => 0,
    }
}

fn in_a_set(key: u32) -> bool
    ensures { result ≡ true }
{
    let mut set = HashSet::new();
    let is_new = set.insert(key);
    let is_new_again = set.insert(key);
    let was_there = set.remove(&key);
    let is_there = set.contains(&key);
    is_new && !is_new_again && was_there && !is_there
}

/// It asks nothing of the map, whatever these first methods do to it.
fn after_anything(map: &mut HashMap<u32, u8>, key: u32) -> bool
    ensures { result ≡ true }
{
    *map.entry(5).or_insert(0) = 2;
    map.values_mut().next();
    map.remove_entry(&5);

    map.insert(key, 1);
    map.contains_key(&key)
}

#[never_panics]
#[total]
fn first_visit(key: u32) -> u8
    ensures { result ≡ 9 }
{
    let mut map = HashMap::new();
    *map.entry(key).or_insert(9)
}

#[never_panics]
#[total]
fn fills(map: &mut HashMap<u8, u8>, set: &mut HashSet<u8>) {
    map.insert(1, 2);
    set.insert(1);
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    fills(&mut HashMap::new(), &mut HashSet::new());
    first_visit(1);
    if in_a_set(3) && after_anything(&mut HashMap::new(), 4) { in_a_map(1, 2) } else { 0 }
}
