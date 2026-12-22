// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what `retain`, `append` and `extend` promise of a map or a set.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

ghost { from Rattle.std.specs.Collections.BTree use keys };

#[never_panics]
pub fn doubled_if_small(map: &mut BTreeMap<u8, u8>)
    ensures { map.old ≡ [ (1, 3), (2, 200) ] → map.new ≡ [ (1, 6) ] }
{
    map.retain(|_key: &u8, value: &mut u8| -> bool
        ensures { (result ≡ ltb value.old 100) × (value.old < 100 → value.new ≡ 2 * value.old) }
    {
        if *value >= 100 {
            return false;
        }
        *value *= 2;
        true
    });
}

#[never_panics]
pub fn above_one(set: &mut BTreeSet<u8>)
    ensures { keys set.old ≡ [ 1, 2 ] → keys set.new ≡ [ 2 ] }
{
    set.retain(|key: &u8| -> bool
        ensures { result ≡ ltb 1 key.now }
    {
        *key > 1
    });
}

#[total]
pub fn merged(map: &mut BTreeMap<u8, u8>, other: &mut BTreeMap<u8, u8>) -> bool
    ensures value {
        map.old ≡ [ (1, 3), (4, 5) ] → other.old ≡ [ (1, 7), (2, 8) ]
        → map.new ≡ [ (1, 7), (2, 8), (4, 5) ]
    }
    ensures empties { result ≡ true }
{
    map.append(other);
    other.is_empty()
}

#[never_panics]
pub fn overwritten(map: &mut BTreeMap<u8, u8>)
    ensures { keys map.new ≡ keys map.old }
{
    for value in map.values_mut() {
        *value = 0;
    }
    for (key, value) in map.iter_mut() {
        *value = *key;
    }
}

#[partial]
pub fn has_added(set: &mut BTreeSet<u8>) -> bool
    ensures { set.old ≡ [] → result ≡ true }
{
    Extend::extend_one(set, 9);
    set.contains(&9)
}

#[total]
pub fn of_arrays(key: u8) -> (HashSet<u8>, HashMap<u8, u8>) {
    (HashSet::from([key]), HashMap::from([(key, 1)]))
}

#[never_panics]
pub fn extended(set: &mut BTreeSet<u8>, map: &mut BTreeMap<u8, u8>, keys: &[u8]) {
    set.extend(keys.iter().copied());
    map.extend(keys.iter().map(|key| (*key, 0)));
}

#[never_panics]
pub fn hashed(set: &mut HashSet<u8>, map: &mut HashMap<u8, u8>, keys: &[u8]) {
    set.extend(keys);
    set.extend(keys.iter().copied());
    map.extend(keys.iter().map(|key| (*key, 0)));
}

#[never_panics]
pub fn built(keys: &[u8], pairs: Vec<(u8, u8)>) -> (BTreeSet<u8>, BTreeMap<u8, u8>) {
    (BTreeSet::from_iter(keys.iter().copied()), BTreeMap::from_iter(pairs))
}

#[never_panics]
pub fn combined(set: &BTreeSet<u8>, key: u8) -> BTreeSet<u8> {
    set | &BTreeSet::from([key])
}
