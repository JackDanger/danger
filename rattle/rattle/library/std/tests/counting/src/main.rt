// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that count what a text or a collection has, with no proof by hand.
#![total]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, LinkedList};
use std::vec::Drain;

fn of_text(text: &str) -> [usize; 2] {
    [text.lines().count(), text.char_indices().count()]
}

fn of_sequences(bytes: &mut [u8], drain: Drain<'_, u8>, vector: Vec<u8>) -> [usize; 5] {
    let lent = bytes.iter_mut().count();
    [
        lent,
        drain.count(),
        vector.into_iter().count(),
        [1, 2, 3].into_iter().count(),
        Some(1).into_iter().count(),
    ]
}

fn of_hashed(map: HashMap<u8, u8>, set: &HashSet<u8>) -> [usize; 5] {
    [
        map.iter().count(),
        map.keys().count(),
        map.values().count(),
        set.iter().count(),
        map.into_iter().count(),
    ]
}

fn of_ordered(map: &BTreeMap<u8, u8>, set: &BTreeSet<u8>, list: &LinkedList<u8>) -> [usize; 5] {
    [
        map.iter().count(),
        map.keys().count(),
        map.values().count(),
        set.iter().count(),
        list.iter().count(),
    ]
}

#[partial]
fn main() -> u8 {
    let pairs = [(1, 2), (3, 4), (1, 5)];
    let mut drained = vec![1, 2, 3, 4, 5];
    let is_right = of_text("") == [0, 0]
        && of_text("a\r\n\né") == [3, 5]
        && of_text("a\n") == [1, 2]
        && of_sequences(&mut [1, 2], drained.drain(1..), vec![]) == [2, 4, 0, 3, 1]
        && drained == [1]
        && of_hashed(HashMap::from(pairs), &HashSet::from([7])) == [2, 2, 2, 1, 2]
        && of_ordered(
            &BTreeMap::from(pairs),
            &BTreeSet::from([7]),
            &LinkedList::from([1, 1, 1]),
        ) == [2, 2, 2, 1, 3];
    if is_right { 0 } else { 1 }
}
