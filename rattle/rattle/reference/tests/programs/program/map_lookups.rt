// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 14

#![dialect(Rust)]

use std::collections::{BTreeMap, HashMap, HashSet};

fn main() -> u8 {
    let (mut by_name, mut by_list, mut set) = (HashMap::new(), HashMap::new(), HashSet::new());
    let (mut sorted_by_name, mut sorted_by_list) = (BTreeMap::new(), BTreeMap::new());
    for n in 0..100u8 {
        by_name.insert(format!("key {n}"), n);
        by_list.insert(vec![n, 1], n);
        sorted_by_name.insert(format!("key {n}"), n);
        sorted_by_list.insert(vec![n, 1], n);
        set.insert(n);
    }
    let (there, absent): (&[u8], &[u8]) = (&[42, 1], &[42]);
    let owned = "key 9".to_owned();
    let answers = [
        by_name.get("key 77") == Some(&77),
        by_name.get(&owned) == Some(&9),
        !by_name.contains_key("key"),
        by_name.remove("key 3") == Some(3),
        by_list.get(there) == Some(&42),
        by_list.get(absent).is_none(),
        sorted_by_name.get("key 77") == Some(&77),
        sorted_by_name.get(&owned) == Some(&9),
        !sorted_by_name.contains_key("key"),
        sorted_by_name.remove("key 3") == Some(3),
        sorted_by_list.get(there) == Some(&42),
        sorted_by_list.get(absent).is_none(),
        set.contains(&99),
        !set.contains(&100),
    ];
    answers.iter().filter(|it| **it).count() as u8
}
