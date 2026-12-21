// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The collections' methods. Hashed keys are sorted before they are shown.

#![dialect(Rust)]

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};
use std::collections::{btree_map, hash_map};

struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0 * 48271 % 0x7fff_ffff;
        self.0 % limit
    }
}

fn mix(sum: &mut u64, value: u64) {
    *sum = (*sum * 31 + value) % 1_000_000_007;
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

macro_rules! maps {
    ($name:ident, $map:ident, $module:ident) => {
        fn $name() {
            let mut map: $map<u8, u32> = $map::new();
            *map.entry(1).or_insert(10) += 1;
            *map.entry(1).or_insert(20) += 1;
            *map.entry(2).or_default() += 2;
            map.entry(3).or_insert_with(|| 30);
            map.entry(3).and_modify(|value| *value += 3).or_insert(0);
            map.entry(4).and_modify(|value| *value += 4).or_insert(40);

            for key in [2u8, 5] {
                match map.entry(key) {
                    $module::Entry::Occupied(mut entry) => {
                        *entry.get_mut() += 1;
                        println!("{} {}", entry.key(), entry.get());
                        println!("{} {}", entry.insert(7), entry.remove());
                    }
                    $module::Entry::Vacant(entry) => {
                        println!("{}", entry.key());
                        *entry.insert(50) += 1;
                    }
                }
            }

            map.retain(|key, value| {
                *value += 1;
                *key != 3
            });
            for value in map.values_mut() {
                *value *= 2;
            }
            println!("{} {}", map.values().sum::<u32>(), map.clone().into_values().sum::<u32>());
            println!("{:?}", map.clone().into_keys().collect::<BTreeSet<u8>>());
            map.clear();
            println!("{} {}", map.is_empty(), map.len());

            let mut loud: $map<Loud, Loud> = $map::new();
            loud.entry(Loud(1)).or_insert(Loud(2));
            loud.entry(Loud(1)).or_insert(Loud(3));
            let values = loud.into_values();
            println!("before");
            for value in values {
                println!("value {}", value.0);
            }
        }
    };
}

maps!(hash_maps, HashMap, hash_map);
maps!(tree_maps, BTreeMap, btree_map);

macro_rules! sets {
    ($name:ident, $set:ident) => {
        fn $name() {
            let (mut left, right) = ($set::<u8>::from([1, 3, 4, 7]), $set::<u8>::from([2, 3, 7, 9]));
            for keys in [&left | &right, &left & &right, &left - &right, &left ^ &right] {
                println!("{:?}", keys.into_iter().collect::<BTreeSet<u8>>());
            }
            println!("{} {}", left.union(&right).count(), left.intersection(&right).count());
            println!("{} {}", right.difference(&left).count(), right.symmetric_difference(&left).count());

            println!("{} {}", left.is_subset(&right), left.is_disjoint(&right));
            left.retain(|key| *key % 4 == 3);
            println!("{} {}", right.is_superset(&left), left.is_disjoint(&$set::<u8>::from([5])));
        }
    };
}

sets!(hash_sets, HashSet);
sets!(tree_sets, BTreeSet);

fn draining() {
    let (mut map, mut set) = (HashMap::<u8, u8>::from([(1, 2)]), HashSet::<u8>::from([3]));
    println!("{:?} {:?}", set.get(&3), set.get(&4));
    println!("{:?} {:?}", map.drain().next(), set.drain().next());
    println!("{map:?} {set:?}");
}

fn ends_of_sets() {
    let mut set = BTreeSet::<u8>::from([5, 1, 9, 3]);
    println!("{:?} {:?} {:?}", set.first(), set.last(), set.range(2..=5).collect::<Vec<_>>());
    println!("{:?} {:?}", set.pop_first(), set.pop_last());
    set.clear();
    println!("{} {:?} {:?}", set.is_empty(), set.pop_first(), set.pop_last());
}

/// It grows to several blocks, and shrinks to none.
fn random_tree_map() {
    let (mut random, mut sum) = (Random(1), 0u64);
    let mut map: BTreeMap<u64, u64> = BTreeMap::new();
    for step in 0..250u64 {
        *map.entry(random.below(400)).or_insert(step) += 1;

        let start = random.below(400);
        let end = start + random.below(200);
        mix(&mut sum, map.range(start..end).next_back().map_or(0, |entry| *entry.1));
        mix(&mut sum, map.range(start..=end).next().map_or(0, |entry| *entry.1));
        mix(&mut sum, map.range(..=end).next_back().map_or(0, |entry| *entry.0));
        mix(&mut sum, map.range(start..).next().map_or(0, |entry| *entry.0));
    }
    println!("{sum} {} {} {}", map.range(..).count(), map.range(50..350).count(), map.range(..7).count());
    println!("{:?} {:?}", map.first_key_value(), map.last_key_value());

    while let Some((key, value)) = if random.below(2) == 0 { map.pop_first() } else { map.pop_last() } {
        mix(&mut sum, key + value);
    }
    println!("{sum} {}", map.len());
}

fn random_queue() {
    let (mut random, mut sum) = (Random(2), 0u64);
    let mut queue: VecDeque<u64> = VecDeque::with_capacity(4);
    for step in 0..400u64 {
        let index = random.below(queue.len() as u64 + 1) as usize;
        match random.below(9) {
            0 | 1 => queue.push_front(step),
            2 | 3 => queue.push_back(step),
            4 => mix(&mut sum, queue.pop_front().unwrap_or(0)),
            5 | 6 => mix(&mut sum, queue.pop_back().unwrap_or(0)),
            7 => queue.insert(index, step),
            _ => mix(&mut sum, queue.remove(index).unwrap_or(0)),
        }
        for element in [queue.front(), queue.get(index), queue.back()] {
            mix(&mut sum, element.copied().unwrap_or(0));
        }
    }
    println!("{sum} {}", queue.len());
}

fn queues() {
    let mut queue = VecDeque::<u8>::from([4, 1, 8, 6]);
    queue.push_front(9);
    queue.push_front(2);
    *queue.front_mut().unwrap() += 1;
    *queue.back_mut().unwrap() += 1;
    println!("{queue:?} {} {}", queue.contains(&9), queue.contains(&2));

    queue.retain(|element| *element != 4);
    queue.truncate(4);
    queue.push_front(5);
    queue.make_contiguous().sort();
    println!("{queue:?}");
}

fn heaps() {
    let mut heap = BinaryHeap::with_capacity(2);
    println!("{}", heap.is_empty());
    heap.push(Reverse(4u8));
    heap.push(Reverse(2u8));
    println!("{} {}", heap.len(), heap.peek().unwrap().0);
    println!("{:?}", BinaryHeap::<u8>::from(vec![3, 9, 1, 4, 4, 0, 7]).into_sorted_vec());
}

fn main() {
    hash_maps();
    tree_maps();
    hash_sets();
    tree_sets();
    draining();
    ends_of_sets();
    random_tree_map();
    random_queue();
    queues();
    heaps();
}
