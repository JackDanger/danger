// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on the methods that lend or test many of a hash map's entries.

#![total]

use std::collections::{HashMap, HashSet};

pub fn mirror(map: &mut HashMap<u8, u8>)
    ensures { map.new ≡ specs.mirrored map.old }
{
    for (key, value) in map.iter_mut() {
        *value = *key;
    }
}

pub fn only_counts(map: &mut HashMap<u8, u8>) -> usize
    ensures { (result ≡ length map.old) × (map.new ≡ map.old) }
{
    map.iter_mut().len()
}

pub fn clear_first(map: &mut HashMap<u8, u8>)
    ensures { map.old ≡ [ (1, 3), (2, 4) ] → specs.seconds map.new ≡ [ 0, 4 ] }
{
    let mut values = map.values_mut();
    if let Some(value) = values.next() {
        *value = 0;
    }
}

#[partial]
pub fn both(map: &mut HashMap<u8, u8>, one: u8, other: u8) -> [Option<&mut u8>; 2]
    ensures {
        (first second : _) → result ≡ [ Some first, Some second ]
        → (specs.get map.old one ≡ Some first.old) × (specs.get map.new other ≡ Some second.new)
    }
{
    map.get_disjoint_mut([&one, &other])
}

pub fn double_small(map: &mut HashMap<u8, u8>, key: u8)
    ensures kept { specs.get map.old key ≡ Some 3 → specs.get map.new key ≡ Some 6 }
    ensures removed { specs.get map.old key ≡ Some 200 → specs.get map.new key ≡ None }
{
    map.retain(
        |_key: &u8, value: &mut u8| -> bool
            ensures { (result ≡ ltb value.old 100) × (value.old < 100 → value.new ≡ 2 * value.old) }
        {
            if *value >= 100 {
                return false;
            }
            *value *= 2;
            true
        },
    );
}

pub fn pop(set: &mut HashSet<u8>) -> Option<u8>
    ensures { length set.old ≡ elim result [ Some _ ↦ length set.new + 1 | None ↦ 0 ] }
{
    let mut keys = set.extract_if(
        |_key: &u8| -> bool
            ensures { result ≡ true }
        { true },
    );
    keys.next()
}
