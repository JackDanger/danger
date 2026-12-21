// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This would never end if a map compared a value twice.

use std::collections::HashMap;

#[derive(Drop, PartialEq)]
struct Nest(u8, HashMap<u8, Nest>);

fn nest(innermost: u8) -> Nest {
    let mut all = Nest(innermost, HashMap::new());
    for _ in 0..100u8 {
        let mut map = HashMap::new();
        map.insert(0, all);
        all = Nest(0, map);
    }
    all
}

fn main() -> u8 {
    if nest(1) == nest(1) && nest(1) != nest(2) { 0 } else { 1 }
}
