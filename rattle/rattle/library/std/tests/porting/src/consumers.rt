// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that run iterators to their ends.

use std::collections::{HashMap, HashSet};

const NAMES: [&str; 2] = ["first", "second"];

#[derive(Clone, Copy)]
pub struct Section {
    kind: u32,
}

#[total]
pub fn hashed(name: &str) -> u64 {
    name.as_bytes().iter().fold(7, |hash, byte| (hash ^ *byte as u64).wrapping_mul(31))
}

#[total]
pub fn are_alike(left: &Vec<u8>, right: &Vec<u8>) -> bool {
    left.iter().zip(right.iter()).all(|(a, b)| *a == *b)
}

#[total]
pub fn first_of_kind(sections: &[Section]) -> Option<&Section> {
    sections.iter().find(|it| it.kind == 1)
}

#[total]
pub fn before_zero(bytes: &[u8]) -> Option<&[u8]> {
    bytes.get(..bytes.iter().position(|byte| *byte == 0)?)
}

#[total]
pub fn listed() -> Vec<&'static str> {
    let mut names = Vec::new();
    for name in NAMES {
        names.push(name);
    }
    names
}

#[total]
pub fn with_main(imports: &mut Vec<u8>, main: Option<u8>)
    ensures { main ≡ None → imports.new ≡ imports.old }
{
    imports.extend(main);
}

#[total]
pub fn with_copies<T: Copy>(items: &mut Vec<T>, more: &[T])
    ensures { items.new ≡ items.old ++ more.now }
{
    items.extend(more);
}

#[total]
pub fn with_all<T: Drop>(items: &mut Vec<T>, more: Vec<T>)
    ensures { items.new ≡ items.old ++ more }
{
    items.extend(more);
}

#[total]
pub fn with_small(items: &mut Vec<u8>, more: &[u8]) {
    items.extend(more.iter().filter(|byte| **byte < 9));
    items.extend([1, 2]);
    items.extend(0..3);
}

#[total]
pub fn mixed_keys(keys: &HashSet<u64>) -> u64 {
    let mut mixed = 0;
    for key in keys.iter() {
        mixed ^= *key;
    }
    mixed
}

#[total]
pub fn has_zero(map: &HashMap<u8, u8>) -> bool {
    map.keys().any(|key| *key == 0) || map.values().any(|value| *value == 0) || map.iter().any(|it| *it.0 == *it.1)
}
