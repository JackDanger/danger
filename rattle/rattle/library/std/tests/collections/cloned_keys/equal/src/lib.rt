// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A map's or a set's clone equals it, with no proof by hand, if each key's and value's clone does.

#![total]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub fn ordered(map: &BTreeMap<u8, u32>) -> BTreeMap<u8, u32>
    ensures { result ≡ map.now }
{
    map.clone()
}

pub fn ordered_keys(set: &BTreeSet<u8>) -> BTreeSet<u8>
    ensures { result ≡ set.now }
{
    set.clone()
}

pub fn hashed(map: &HashMap<u8, u32>) -> HashMap<u8, u32>
    ensures { result ≡ map.now }
{
    map.clone()
}

pub fn hashed_keys(set: &HashSet<u8>) -> HashSet<u8>
    ensures { result ≡ set.now }
{
    set.clone()
}
