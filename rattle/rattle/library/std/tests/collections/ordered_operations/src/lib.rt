// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what the operations on two ordered sets promise, and on what `from` and `extend` do.

use std::collections::{BTreeMap, BTreeSet};

#[partial]
pub fn has_both(one: &BTreeSet<u32>, other: &BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one & other).contains(&key) == (one.contains(&key) && other.contains(&key))
}

#[partial]
pub fn has_either(one: &BTreeSet<u32>, other: &BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one | other).contains(&key) == (one.contains(&key) || other.contains(&key))
}

#[partial]
pub fn has_own(one: &BTreeSet<u32>, other: &BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one - other).contains(&key) == (one.contains(&key) && !other.contains(&key))
}

#[partial]
pub fn has_just_one(one: &BTreeSet<u32>, other: &BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one ^ other).contains(&key) == (one.contains(&key) != other.contains(&key))
}

#[total]
pub fn is_within(part: &BTreeSet<u32>, whole: &BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    !part.is_subset(whole) || !part.contains(&key) || whole.contains(&key)
}

#[total]
pub fn is_within_itself(set: &BTreeSet<u32>) -> bool
    ensures { result ≡ true }
{
    set.is_superset(set)
}

#[total]
pub fn is_apart(one: &BTreeSet<u32>, other: &BTreeSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    !one.is_disjoint(other) || !one.contains(&key) || !other.contains(&key)
}

#[total]
pub fn first_is_shared(one: &BTreeSet<u32>, other: &BTreeSet<u32>) -> bool
    ensures { result ≡ true }
{
    match one.intersection(other).next() {
        Some(key) => one.contains(key) && other.contains(key),
        None => true,
    }
}

#[total]
pub fn mixed(one: &BTreeSet<u32>, other: &BTreeSet<u32>) -> u32 {
    let mut mixed = 0;
    for key in one.symmetric_difference(other) {
        mixed ^= *key;
    }
    mixed
}

#[partial]
pub fn last_value(first: u8, second: u8) -> u8
    ensures { result ≡ second }
{
    let map = BTreeMap::from([(2u32, first), (1, 0), (2, second)]);
    map[&2]
}

#[partial]
pub fn is_listed(key: u32) -> bool
    ensures { result ≡ true }
{
    BTreeSet::from([7, key]).contains(&key)
}

#[partial]
pub fn stays(set: &mut BTreeSet<u32>, key: u32, others: Vec<u32>) -> bool
    ensures { result ≡ true }
{
    set.replace(key);
    set.extend(others);
    set.get(&key).is_some()
}
