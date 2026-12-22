// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what the operations on two hash sets promise.

#![total]

use std::collections::HashSet;

pub fn has_both(one: &HashSet<u32>, other: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one & other).contains(&key) == (one.contains(&key) && other.contains(&key))
}

pub fn has_either(one: &HashSet<u32>, other: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one | other).contains(&key) == (one.contains(&key) || other.contains(&key))
}

pub fn has_own(one: &HashSet<u32>, other: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one - other).contains(&key) == (one.contains(&key) && !other.contains(&key))
}

pub fn has_just_one(one: &HashSet<u32>, other: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    (one ^ other).contains(&key) == (one.contains(&key) != other.contains(&key))
}

pub fn is_within(part: &HashSet<u32>, whole: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    !part.is_subset(whole) || !part.contains(&key) || whole.contains(&key)
}

pub fn is_within_itself(set: &HashSet<u32>) -> bool
    ensures { result ≡ true }
{
    set.is_superset(set)
}

pub fn is_apart(one: &HashSet<u32>, other: &HashSet<u32>, key: u32) -> bool
    ensures { result ≡ true }
{
    !one.is_disjoint(other) || !one.contains(&key) || !other.contains(&key)
}

pub fn first_is_shared(one: &HashSet<u32>, other: &HashSet<u32>) -> bool
    ensures { result ≡ true }
{
    match one.intersection(other).next() {
        Some(key) => one.contains(key) && other.contains(key),
        None => true,
    }
}

pub fn mixed(one: &HashSet<u32>, other: &HashSet<u32>) -> u32 {
    let mut mixed = 0;
    for key in one.symmetric_difference(other) {
        mixed ^= *key;
    }
    mixed
}
