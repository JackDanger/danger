// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::binary_heap::PeekMut;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, LinkedList, VecDeque, hash_map};
use std::ops::Bound::{Excluded, Included, Unbounded};

fn queues() {
    let mut queue: VecDeque<u32> = (3..8).collect();
    queue.push_front(2);
    queue.push_front(1);
    println!("{:?} {:?}", queue.range(1..4).collect::<Vec<_>>(), queue.binary_search(&5));
    queue.swap(0, 6);
    queue.rotate_left(2);
    println!("{:?}", queue.drain(..2).collect::<Vec<_>>());
    let mut rest = queue.split_off(3);
    rest.append(&mut queue);
    println!("{queue:?} {rest:?}");

    let mut list: LinkedList<u32> = (1..4).collect();
    list.push_front(0);
    let tail = list.split_off(2);
    println!("{list:?} {tail:?} {:?}", tail.back());
}

fn heaps() {
    let mut heap: BinaryHeap<u32> = (1..8).collect();
    *heap.peek_mut().unwrap() = 0;
    println!("{}", PeekMut::pop(heap.peek_mut().unwrap()));
    heap.retain(|value| *value != 3);
    println!("{:?}", heap.into_sorted_vec());
}

fn trees() {
    let mut map: BTreeMap<u32, u32> = (0..200).map(|key| (key, 0)).collect();
    for (key, value) in map.range_mut(60..130) {
        *value = *key;
    }
    let mut upper = map.split_off(&100);
    println!("{} {:?}", map.len(), map.range((Excluded(&97u32), Unbounded)));
    println!("{} {:?}", upper.len(), upper.range((Excluded(128u32), Included(130u32))));
    map.append(&mut upper);
    println!("{:?} {}", map.last_entry().unwrap().remove_entry(), map.values().sum::<u32>());
    println!("{} {}", map.values_mut().len(), map.clone().into_keys().skip(9).len());

    let mut set: BTreeSet<String> = ["a", "b", "c"].iter().map(|key| key.to_string()).collect();
    println!("{:?} {:?} {set:?}", set.take("b"), set.split_off("c"));
    let both = set.union(&set);
    println!("{}", both.count());
}

fn hashed() {
    let mut map: HashMap<String, usize> = HashMap::new();
    map.entry(String::from("one")).or_insert_with_key(|key| key.len());
    map.entry(String::from("three")).insert_entry(5);
    println!("{:?}", map.extract_if(|_, value| *value == 5).collect::<Vec<_>>());
    map.shrink_to_fit();
    let keys: hash_map::Keys<'_, String, usize> = map.keys();
    println!("{keys:?} {:?} {:?}", map.values(), map.get_key_value("one"));

    let mut set: HashSet<u32> = HashSet::new();
    println!("{:?} {:?} {:?}", set.replace(1), set.replace(1), set.take(&1));
}

fn draining() {
    let mut map: HashMap<u32, u32> = (0..20).zip(0..20).collect();
    let mut set: HashSet<u32> = (0..20).collect();
    let mut heap: BinaryHeap<u32> = (0..20).collect();
    let mut queue: VecDeque<u32> = (0..20).collect();
    let before = [map.capacity(), set.capacity(), heap.capacity(), queue.capacity()];
    println!("{}", map.drain().count() + set.drain().count() + heap.drain().count() + queue.drain(..).count());
    println!("{}", before == [map.capacity(), set.capacity(), heap.capacity(), queue.capacity()]);
}

fn main() {
    queues();
    heaps();
    trees();
    hashed();
    draining();
}
