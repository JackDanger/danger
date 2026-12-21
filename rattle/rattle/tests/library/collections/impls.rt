// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The collections' impls, and that a method look-up sees them.

#![dialect(Rust)]

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};

trait WithImpls: Drop {
    fn has_impls(self) -> bool {
        true
    }
}

impl<T: Clone + Default + std::fmt::Debug + IntoIterator> WithImpls for T {}

trait WithoutImpls {
    fn has_impls(&mut self) -> bool {
        false
    }
}

impl<T> WithoutImpls for T {}

fn look_ups() {
    println!("{}", HashMap::<u8, u8>::new().has_impls());
    println!("{}", HashSet::<u8>::new().has_impls());
    println!("{}", BTreeMap::<u8, u8>::new().has_impls());
    println!("{}", BTreeSet::<u8>::new().has_impls());
    println!("{}", VecDeque::<u8>::new().has_impls());
    println!("{}", BinaryHeap::<u8>::new().has_impls());
}

fn hash_maps() {
    let mut map = HashMap::<u8, u8>::from([(1, 2), (1, 3)]);
    for (key, value) in &mut map {
        *value += *key;
    }
    println!("{map:?} {map:#?}");

    map.extend([(2, 5)]);
    let other: HashMap<_, _> = [(2u8, 5u8), (1, 4)].into_iter().collect();
    println!("{} {}", map == other, map.iter().clone().len());
}

fn hash_sets() {
    let mut set = HashSet::<u8>::from([7, 7]);
    println!("{set:?}");

    set.extend([8u8]);
    set.extend(&[9u8]);
    println!("{} {}", set.len(), set.is_subset(&HashSet::<u8>::from([9, 8, 7])));
}

fn tree_maps() {
    let mut map = BTreeMap::<u8, u8>::from([(3, 1), (1, 2), (3, 4)]);
    for (key, value) in &mut map {
        *value += *key;
    }
    println!("{map:?} {}", map[&3]);
}

/// It has several blocks, and each iterator's two ends meet inside one.
fn large_tree_map() {
    let mut map: BTreeMap<u32, u32> = (0..200u32).zip(1000..1200u32).collect();

    let mut entries = map.iter_mut();
    while let Some((_, first)) = entries.next() && let Some((_, last)) = entries.next_back() {
        std::mem::swap(first, last);
    }

    let mut values = map.values();
    println!("{:?} {:?} {}", values.next(), values.next_back(), values.len());
    println!("{:?} {}", map.keys().next_back(), map.iter().len());

    let (mut entries, mut sum) = (map.into_iter(), 0);
    while let Some(first) = entries.next() && let Some(last) = entries.next_back() {
        sum += first.0 * last.1;
    }
    println!("{sum}");
}

fn tree_sets() {
    let set = BTreeSet::<u8>::from([3, 1, 2]);
    println!("{set:?} {:?}", set.iter().enumerate().next_back());
    println!("{:?}", set.into_iter().next_back());
}

fn queues() {
    let mut queue = VecDeque::<u8>::from([1, 2, 3]);
    queue.pop_front();
    queue.extend([4u8]);
    queue.extend(&[5u8]);
    queue[1] = 30;
    for element in &mut queue {
        *element += 1;
    }
    println!("{queue:?} {} {:?}", queue[2], queue.iter().enumerate().next_back());

    let same = VecDeque::<u8>::from(vec![3, 31, 5, 6]);
    println!("{} {}", queue == same, queue == VecDeque::<u8>::from([3, 31]));
    println!("{} {:?}", queue < VecDeque::<u8>::from([4]), queue.cmp(&same));
    println!("{}", HashSet::<VecDeque<u8>>::from([queue.clone(), same]).len());
    println!("{:?} {:?}", Vec::<u8>::from(queue.clone()), queue.into_iter().next_back());
}

fn heaps() {
    let mut heap = BinaryHeap::<u8>::from([1, 5, 2, 7, 3, 7, 4, 9]);
    println!("{heap:?} {:?}", Vec::<u8>::from(heap.clone()));

    heap.extend([10u8]);
    heap.extend(&[0u8]);
    let mut collected: BinaryHeap<_> = heap.into_iter().collect();
    while let Some(greatest) = collected.pop() {
        print!("{greatest},");
    }
    println!();
}

fn main() {
    look_ups();
    hash_maps();
    hash_sets();
    tree_maps();
    large_tree_map();
    tree_sets();
    queues();
    heaps();
}
