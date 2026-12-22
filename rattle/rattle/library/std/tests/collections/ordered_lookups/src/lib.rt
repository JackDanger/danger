// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a look-up finds after a change, in any map.

use std::collections::BTreeMap;

pub fn finds_inserted(map: &mut BTreeMap<u32, u8>, key: u32, value: u8) -> Option<u8>
    ensures { result ≡ Some value }
{
    map.insert(key, value);
    map.get(&key).copied()
}

pub fn keeps_the_others(map: &mut BTreeMap<u32, u8>, key: u32, other: u32) -> bool
    requires { other < key }
    ensures { result ≡ true }
{
    let had = map.contains_key(&other);
    map.remove(&key);
    had == map.contains_key(&other)
}

pub fn finds_written(map: &mut BTreeMap<u32, u8>, key: u32) -> Option<u8>
    ensures { (result ≡ None) ⊎ (result ≡ Some 7) }
{
    *map.get_mut(&key)? = 7;
    map.get(&key).copied()
}
