// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cmp::Ordering;
use std::collections::{BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};

trait At {
    fn at(&self, index: usize) -> &u8;

    fn at_mut(&mut self, index: usize) -> &mut u8;

    fn extend_from_own(&mut self, start: usize, end: usize);
}

impl At for Vec<u8> {
    fn at(&self, index: usize) -> &u8 {
        &self[index % self.len()]
    }

    fn at_mut(&mut self, index: usize) -> &mut u8 {
        let len = self.len();
        &mut self[index % len]
    }

    fn extend_from_own(&mut self, start: usize, end: usize) {
        self.truncate(self.len() + start - end);
    }
}

trait Chunks {
    fn chunk_at_mut(&mut self, start: usize) -> &mut [u8; 2];
}

impl Chunks for [u8] {
    fn chunk_at_mut(&mut self, start: usize) -> &mut [u8; 2] {
        let len = self.len();
        self[start % len..].first_chunk_mut().unwrap()
    }
}

/// The library has functions of these names, which check no bound.
fn own_methods() {
    let (mut ring, far) = (vec![0u8; 4], 1 << 40);
    *ring.chunk_at_mut(far) = [7, 8];
    *Vec::at_mut(&mut ring, far + 2) = 9;
    ring.extend_from_own(far, far);
    println!("a trait's `at`: {} and {} of {ring:?}", ring.at(far), Vec::at(&ring, far + 1));
}

struct Inner {
    address: usize,
}

impl Drop for Inner {
    fn drop(&mut self) {
        println!("dropped in place: {}", self as *mut Inner as usize == self.address);
    }
}

struct Outer(Inner);

impl Drop for Outer {
    fn drop(&mut self) {}
}

/// Its two orders disagree.
#[derive(PartialEq, Eq, PartialOrd)]
struct Torn(u8);

impl Ord for Torn {
    fn cmp(&self, other: &Torn) -> Ordering {
        other.0.cmp(&self.0)
    }
}

/// All of these are equal.
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("-{} ", self.0);
    }
}

impl PartialEq for Loud {
    fn eq(&self, _other: &Loud) -> bool {
        true
    }
}

impl Eq for Loud {}

impl PartialOrd for Loud {
    fn partial_cmp(&self, _other: &Loud) -> Option<Ordering> {
        Some(Ordering::Equal)
    }
}

impl Ord for Loud {
    fn cmp(&self, _other: &Loud) -> Ordering {
        Ordering::Equal
    }
}

fn collections() {
    let mut numbers = vec![1u8, 1, 2];
    let start = &raw const numbers[0] as usize;
    numbers.retain(|n| *n < 2);
    println!("the buffer stays: {}", start == &raw const numbers[0] as usize);

    let mut queue = VecDeque::new();
    for n in 1..4 {
        queue.push_back(Loud(n));
    }
    queue.pop_front();
    drop(queue);

    let mut rest = vec![Loud(1), Loud(2), Loud(3), Loud(4)].into_iter();
    rest.next();

    let set: BTreeSet<Loud> = rest.collect();
    print!("and then ");
    drop(set);
    println!("last");
}

#[derive(PartialEq, Eq, Hash)]
struct Key(u8);

impl Drop for Key {
    fn drop(&mut self) {
        println!("key {}", self.0);
    }
}

fn iterators() {
    let (mut maybe, mut outcome) = (Some([1u8]), Ok::<_, u8>([2u8]));
    for item in (&mut maybe).into_iter().chain((&mut outcome).into_iter()) {
        item[0] += 5;
    }
    println!("{maybe:?} {:?}", (&outcome).into_iter().copied().next());

    let mut rows = Box::new([[1u8]]);
    for row in (&mut rows).into_iter() {
        row[0] = 9;
    }
    println!("{rows:?}");

    for _ in Box::new([Key(9)]).into_iter() {}
    let boxed: Box<std::ops::Range<u8>> = Box::new(0..5u8).into_iter();
    println!("the box is used up, and this one has {}", boxed.len());

    let mut set = HashSet::new();
    set.insert(Key(1));
    for _ in set.into_iter() {}
    println!("the set is used up");

    let mut map = HashMap::new();
    map.insert(Key(13), Key(14));
    for _ in map.into_iter() {}
    println!("and so is the map");
}

fn captures() {
    let (mut first, second, mut count) = (Key(2), Key(3), 0);
    let _assigns = move || (first, count) = (second, 1);

    let (mut left, mut right) = (Key(5), Key(6));
    let _assigns_again = move || {
        (left, right) = (Key(0), Key(0));
        left = Key(0);
    };

    let (mut target, source, mut slots) = (Key(10), Key(11), [0]);
    let _nested = move || (slots[0], slots[{ target = source; 0 }]) = (1, 2);

    let (boxed, _later) = (Box::new((Key(7),)), Key(8));
    let _mentions = move || {
        let _ = boxed.0;
        let (_,) = *boxed;
        let _: Key = boxed.0;
        let _ = boxed.0 else { return };
        match *boxed {
            (_,) | _ => {}
        }
    };
}

fn called_at_once() {
    let (mut count, key) = (0u8, Key(12));
    (|| count += 1)();
    (move |_step: u8| drop(key))(count);
    println!("called at once: {count}");
}

fn boxed_tuple() {
    let mut tuple = Box::new((Inner { address: 0 }, Key(4)));
    tuple.0.address = &raw const tuple.0 as usize;
}

fn main() {
    iterators();
    captures();
    boxed_tuple();
    called_at_once();
    collections();
    own_methods();

    let (mut first, mut second) = (0u8, 0u8);
    let mut target = &mut first;
    *target += &{ target = &mut second; 1 };
    *target += 10;
    println!("the place comes first: {first} {second}");

    let mut heap = BinaryHeap::new();
    for n in [2, 5, 1, 4, 3, 6] {
        heap.push(Torn(n));
    }
    while let Some(top) = heap.pop() {
        print!("{} ", top.0);
    }

    let mut buffer = [9u8; 4];
    'é'.encode_utf8(&mut buffer);
    println!("and an unused byte: {}", buffer[3]);

    let mut outer = Outer(Inner { address: 0 });
    outer.0.address = &raw const outer.0 as usize;
}
