// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nor can the dialect's methods that compare, if the elements' comparisons don't.

#![dialect(Rust)]

use std::collections::binary_heap::PeekMut;
use std::collections::{BinaryHeap, LinkedList, VecDeque};
use std::hash::{DefaultHasher, Hash};

pub fn dedup(items: &mut Vec<u8>) {
    items.dedup();
    items.dedup_by_key(|it| *it / 2);
}

pub fn has(queue: &VecDeque<u8>, list: &LinkedList<u8>, wanted: &u8) -> bool {
    queue.contains(wanted)
        && list.contains(wanted)
        && queue.binary_search(wanted).is_ok()
        && queue.binary_search_by_key(wanted, |it| *it / 2).is_ok()
}

pub fn queues(one: &VecDeque<u8>, other: &VecDeque<u8>, state: &mut DefaultHasher) -> bool {
    one.hash(state);
    one == other || one < other || one.cmp(other).is_gt()
}

pub fn lists(one: &LinkedList<u8>, other: &LinkedList<u8>, state: &mut DefaultHasher) -> bool {
    one.hash(state);
    one == other || one < other || one.cmp(other).is_gt()
}

pub fn edit(heap: &mut BinaryHeap<u8>) -> Option<u8> {
    heap.clear();
    heap.push(1);
    heap.extend([2, 3]);
    heap.extend(&[4, 5]);
    heap.retain(|it| *it != 2);
    heap.pop()?;
    *heap.peek_mut()? = 0;
    Some(PeekMut::pop(heap.peek_mut()?))
}

pub fn sorted(items: Vec<u8>) -> Vec<u8> {
    let mut heap = BinaryHeap::from(items);
    heap.append(&mut BinaryHeap::from([1, 2]));
    heap.append(&mut BinaryHeap::from_iter(0..3));
    BinaryHeap::from_native(heap.into_native()).into_sorted_vec()
}
