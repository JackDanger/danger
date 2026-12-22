// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what the maps' iterators promise, and on which key is stored.

use std::collections::{BTreeMap, BTreeSet};

ghost { from Rattle.core.specs.Traits.Cmp use Equal };
ghost { from Rattle.std.specs.Collections.BTree use keys };

#[partial]
pub fn in_order(map: BTreeMap<u8, u8>) -> Vec<(u8, u8)>
    ensures { result ≡ map }
{
    map.into_iter().collect()
}

#[partial]
pub fn has_least(set: &mut BTreeSet<u8>) -> bool
    ensures { result ≡ false → set.old ≡ [] }
{
    set.pop_first().is_some()
}

pub fn first_key(map: BTreeMap<u8, u8>) -> Option<u8>
    ensures { (key value : ℕ) → map ≡ [ (key, value) ] → result ≡ Some key }
{
    map.into_keys().next()
}

#[total]
pub fn keys_in_order(set: &BTreeSet<u8>) -> Vec<u8>
    ensures { result ≡ keys set.now }
{
    set.iter().copied().collect()
}

#[total]
pub fn has_zero(set: &BTreeSet<u8>) -> bool {
    set.iter().any(|key| *key == 0)
}

#[total]
pub fn mixed(map: &BTreeMap<u8, u8>) -> u8 {
    let mut mixed = 0;
    for (key, value) in map {
        mixed ^= *key ^ *value;
    }
    mixed
}

#[total]
pub fn greatest_value(map: BTreeMap<u8, u8>) -> Option<u8> {
    map.into_values().rev().max()
}

#[total]
pub fn only_key(set: &BTreeSet<u8>) -> Option<&u8>
    requires { set.now ≡ [ (1, tt) ] }
    ensures { (key : _) → result ≡ Some key → key.now ≡ 1 }
{
    set.iter().next_back()
}

// ---- Of two keys that tie, the stored one comes back.

pub fn shown_key<'a, K: Ord>(map: &'a BTreeMap<K, u8>, sought: &K) -> Option<(&'a K, &'a u8)>
    ensures {
        (stored : K) → map.now ≡ [ (stored, 1) ] → K-Ord.cmp sought.now stored ≡ Equal
        → elim result [ Some it ↦ it.0.now ≡ stored | None ↦ ⊥ ]
    }
{
    map.get_key_value(sought)
}

#[partial]
pub fn first_stays<K: Ord + Drop>(first: K, second: K, sought: &K) -> Option<(K, u8)>
    requires { (K-Ord.cmp second first ≡ Equal) × (K-Ord.cmp sought.now first ≡ Equal) }
    ensures { result ≡ Some (first, 2) }
{
    let mut map = BTreeMap::new();
    map.insert(first, 1);
    map.insert(second, 2);
    map.remove_entry(sought)
}

#[partial]
pub fn replaced<K: Ord + Drop>(first: K, second: K, sought: &K) -> (Option<K>, Option<K>)
    requires { (K-Ord.cmp second first ≡ Equal) × (K-Ord.cmp sought.now second ≡ Equal) }
    ensures { result ≡ (Some first, Some second) }
{
    let mut set = BTreeSet::new();
    set.insert(first);
    let old = set.replace(second);
    (old, set.take(sought))
}
