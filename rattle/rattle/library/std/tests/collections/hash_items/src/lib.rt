// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what a hash map's iterators promise, and on which key is stored.

use core::hash::Hash;
use std::collections::{BTreeMap, HashMap, HashSet};

ghost { from Rattle.std.specs.Lemmas.Hashed use first_key };

#[partial]
pub fn has_every_key(map: &HashMap<u8, u8>) -> bool
    ensures { result ≡ true }
{
    let keys: Vec<&u8> = map.keys().collect();
    keys.len() == map.iter().len()
}

pub fn is_drained(map: &mut HashMap<u8, u8>) -> bool
    ensures { result ≡ true }
{
    let before = map.iter().len();
    map.drain().len() == before && map.is_empty()
}

// ---- A call of `len` tells a proof that the items are finite.

#[total]
pub fn has_zero(map: &HashMap<u8, u8>) -> bool {
    let mut values = map.values();
    values.len() != 0 && values.any(|value| *value == 0)
}

#[total]
pub fn mixed(map: &HashMap<u8, u8>) -> u8 {
    let entries = map.iter();
    if entries.len() == 0 { 0 } else { entries.fold(0, |so_far, (key, value)| so_far ^ *key ^ *value) }
}

#[total]
pub fn are_even(set: HashSet<u8>) -> bool {
    let mut keys = set.into_iter();
    keys.len() == 0 || keys.all(|key| key % 2 == 0)
}

#[total]
pub fn has_late_zero(map: BTreeMap<u8, u8>) -> bool {
    let values = map.into_values();
    values.len() != 0 && values.rev().any(|value| value == 0)
}

// ---- Of two equal keys, the stored one comes back.

pub fn first_stays<K: Hash + Eq + Drop>(first: K, second: K, sought: &K) -> Option<(K, u8)>
    requires { (K-PartialEq.eq second first ≡ true) × (K-PartialEq.eq sought.now first ≡ true) }
    ensures { result ≡ Some (first, 2) }
{
    let mut map = HashMap::new();
    map.insert(first, 1);
    map.insert(second, 2);
    map.remove_entry(sought)
}

pub fn replaced<K: Hash + Eq + Drop>(first: K, second: K, sought: &K) -> (Option<K>, Option<K>)
    requires { (K-PartialEq.eq second first ≡ true) × (K-PartialEq.eq sought.now first ≡ true) }
    ensures { result ≡ (Some first, Some second) }
{
    let mut set = HashSet::new();
    set.insert(first);
    let old = set.replace(second);
    (old, set.take(sought))
}

pub fn is_shown(key: u8) -> bool
    ensures { result ≡ true }
{
    let mut map = HashMap::new();
    map.insert(key, 1);
    map.reserve(9);
    let Some((stored, _)) = map.get_key_value(&key) else { return false };
    *stored == key && *map.entry(key).key() == key
}

#[partial]
pub fn outlasts_more<K: Hash + Eq + Drop>(first: K, more: Vec<(K, u8)>, sought: &K) -> Option<K>
    requires { K-PartialEq.eq sought.now first ≡ true }
    ensures { result ≡ Some first }
{
    let mut map = HashMap::new();
    Extend::extend_one(&mut map, (first, 1));
    map.extend(more);
    Some(map.remove_entry(sought)?.0)
}

#[partial]
pub fn outlasts_copies<K: Hash + Eq + Copy>(first: K, more: &[K], sought: &K) -> Option<K>
    requires { K-PartialEq.eq sought.now first ≡ true }
    ensures { result ≡ Some first }
{
    let mut set: HashSet<K> = HashSet::new();
    Extend::extend_one(&mut set, &first);
    set.extend(more);
    set.take(sought)
}

#[partial]
pub fn first_in_map<K: Hash + Eq + Drop>(entries: Vec<(K, u8)>, sought: &K) -> Option<(K, u8)>
    ensures {
        elim result [ Some it ↦ Some it.0 | None ↦ None ]
        ≡ first_key (λ it. it.0) (K-PartialEq.eq sought.now) entries
    }
{
    let mut map: HashMap<K, u8> = entries.into_iter().collect();
    map.remove_entry(sought)
}

#[partial]
pub fn first_in_set<K: Hash + Eq + Drop>(keys: Vec<K>, sought: &K) -> Option<K>
    ensures { result ≡ first_key (λ it. it) (K-PartialEq.eq sought.now) keys }
{
    let mut set: HashSet<K> = keys.into_iter().collect();
    set.take(sought)
}
