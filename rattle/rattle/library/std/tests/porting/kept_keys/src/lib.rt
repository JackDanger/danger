// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a hash map keeps with any hasher.

use core::hash::BuildHasher;
use std::collections::{HashMap, HashSet};

ghost { from Rattle.std.specs.Collections.Hashed use SameKeys, entries, size };

pub fn lend_two<S: BuildHasher>(map: &mut HashMap<u8, u8, S>)
    ensures keys { SameKeys map.old map.new }
    ensures count { size map.new ≡ size map.old }
{
    let _ = map.get_disjoint_mut([&1, &2]);
}

pub fn count(map: &HashMap<u8, u8>) -> usize
    ensures { result ≡ length (entries map.now) }
{
    map.len()
}

pub fn count_keys(set: &HashSet<u8>) -> usize
    ensures { result ≡ length (entries set.now) }
{
    set.len()
}
