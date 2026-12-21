// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what a B-tree's ranges, loans and clones promise.

ghost { from Rattle.std.specs.Collections.BTree use keys };

use std::collections::btree_map::IterMut;
use std::collections::{BTreeMap, BTreeSet};

#[total]
pub fn last_below(map: &BTreeMap<u8, u8>) -> Option<u8>
    requires { map.now ≡ [ (1, 10), (2, 20), (3, 30) ] }
    ensures { result ≡ Some 20 }
{
    Some(*map.range(..3).next_back()?.1)
}

#[total]
pub fn first_from(set: &BTreeSet<u8>) -> Option<u8>
    requires { set.now ≡ [ (1, tt), (3, tt) ] }
    ensures { result ≡ Some 3 }
{
    Some(*set.range(2..).next()?)
}

#[total]
pub fn zero(map: &mut BTreeMap<u8, u8>)
    ensures { map.new ≡ specs.zeroed map.old }
{
    for (_, value) in map.iter_mut() {
        *value = 0;
    }
}

/// What an iterator hasn't lent stays as it is.
#[total]
pub fn zero_first(map: &mut BTreeMap<u8, u8>)
    requires { map.old ≡ [ (1, 10), (2, 20) ] }
    ensures { map.new ≡ [ (1, 0), (2, 20) ] }
{
    if let Some(value) = map.values_mut().next() {
        *value = 0;
    }
}

#[total]
pub fn zero_second(map: &mut BTreeMap<u8, u8>)
    requires { map.old ≡ [ (1, 10), (2, 20), (3, 30) ] }
    ensures { map.new ≡ [ (1, 10), (2, 0), (3, 30) ] }
{
    if let Some((_, value)) = map.range_mut(2..).next() {
        *value = 0;
    }
}

#[partial]
pub fn take_large(map: &mut BTreeMap<u8, u8>) -> Option<(u8, u8)>
    requires { map.old ≡ [ (1, 20) ] }
    ensures { (result ≡ Some (1, 20)) × (map.new ≡ []) }
{
    let is_large = |_key: &u8, value: &mut u8| -> bool
        ensures { (result ≡ leb 15 value.old) × (value.new ≡ value.old) }
    {
        *value >= 15
    };
    map.extract_if(.., is_large).next()
}

/// The values' clones needn't equal them.
#[partial]
pub fn cloned<V: Clone>(map: &BTreeMap<u8, V>) -> BTreeMap<u8, V>
    requires { keys map.now ≡ [ 1 ] }
    ensures { keys result ≡ [ 1 ] }
{
    map.clone()
}

#[total]
pub fn signed_lengths(map: &BTreeMap<u8, u8>, set: &BTreeSet<u8>) -> (i64, i64) {
    (map.len() as i64, set.len() as i64)
}

/// The keys needn't be `Sync`.
pub fn for_another_thread<K: Ord + Send, V: Send>(map: &mut BTreeMap<K, V>) -> IterMut<'_, K, V> {
    sendable(map.iter_mut())
}

fn sendable<T: Send>(value: T) -> T {
    value
}
