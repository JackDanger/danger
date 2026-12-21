// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that flatten options and lists, with no proof by hand.
#![total]

use std::collections::BTreeMap;

fn of_key(lists: &BTreeMap<u8, Vec<u8>>, key: u8) -> u8 {
    let mut seen = 0;
    for byte in lists.get(&key).into_iter().flatten() {
        seen |= *byte;
    }
    seen
}

fn of_slice(bytes: Option<&[u8]>) -> u8 {
    let mut seen = 0;
    for byte in bytes.into_iter().flatten() {
        seen |= *byte;
    }
    seen
}

fn has_seven(given: &Vec<Option<u8>>) -> bool {
    given.iter().flatten().any(|it| *it == 7)
}

fn clear(slots: &mut Vec<Option<u8>>) {
    for slot in slots.iter_mut().flatten() {
        *slot = 0;
    }
}

fn of_array(names: [Option<u8>; 3]) -> u8 {
    let mut seen = 0;
    for name in names.into_iter().flatten() {
        seen |= name;
    }
    seen
}

fn of_others(results: &[Result<u8, u8>], list: Option<Vec<u8>>, pair: Option<[u8; 2]>) -> u8 {
    let mut seen = 0;
    for byte in results.iter().flatten() {
        seen |= *byte;
    }
    for byte in list.into_iter().flatten() {
        seen |= byte;
    }
    for byte in pair.into_iter().flatten() {
        seen |= byte;
    }
    seen
}

#[partial]
fn main() -> u8 {
    let mut lists = BTreeMap::new();
    lists.insert(1, vec![1, 2]);
    let mut slots = vec![Some(7), None];
    let had_seven = has_seven(&slots);
    clear(&mut slots);
    let is_right = of_key(&lists, 1) == 3
        && of_key(&lists, 2) == 0
        && of_slice(Some(&[4])) == 4
        && had_seven
        && !has_seven(&slots)
        && of_array([Some(1), None, Some(4)]) == 5
        && of_others(&[Ok(1), Err(2)], Some(vec![4]), Some([8, 16])) == 29;
    if is_right { 0 } else { 1 }
}
