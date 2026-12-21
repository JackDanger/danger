// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{HashMap, HashSet};

fn main() {
    let mut map: HashMap<String, u32> = ["a", "b", "c"].iter().zip(1..).map(|(k, v)| (k.to_string(), v)).collect();
    println!("{} {}", map.try_reserve(100).is_ok(), map.capacity() >= 103);
    println!("{} {}", map.try_reserve(usize::MAX).is_err(), map.try_reserve(usize::MAX / 4).is_err());
    let mut set: HashSet<u8> = (0..9).collect();
    println!("{} {} {}", set.try_reserve(50).is_ok(), set.try_reserve(usize::MAX).is_err(), set.contains(&8));

    let [a, missing, c] = map.get_disjoint_mut(["a", "z", "c"]);
    std::mem::swap(a.unwrap(), c.unwrap());
    println!("{missing:?}");
    println!("{} {} {}", map["a"], map["b"], map["c"]);
    println!("{:?}", map.get_disjoint_mut(["z", "z"]));
}
