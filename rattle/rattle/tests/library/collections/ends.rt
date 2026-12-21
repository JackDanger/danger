// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `VecDeque` that wraps around, and a `LinkedList` that is cut and joined.

#![dialect(Rust)]

use std::collections::{LinkedList, VecDeque};

struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("drop {} ", self.0);
    }
}

/// It holds `0..len` in eight slots, and its first `front` elements are at their end.
fn wrapped(front: u32, len: u32) -> VecDeque<u32> {
    let mut queue = VecDeque::with_capacity(8);
    for value in front..len {
        queue.push_back(value);
    }
    for value in (0..front).rev() {
        queue.push_front(value);
    }
    queue
}

fn rings() {
    for (front, len) in [(2, 6), (4, 6), (3, 7), (5, 8)] {
        let mut queue = wrapped(front, len);
        println!("{:?} {} {}", queue.as_slices(), queue == wrapped(3, len), queue == wrapped(3, 5));

        queue.rotate_left(2);
        queue.rotate_right(1);
        queue.remove(1);
        queue.insert(4, 9);
        queue.remove(4);
        queue.insert(1, 8);
        println!("{:?} {:?}", queue.make_contiguous(), wrapped(front, len).make_contiguous());

        let mut queue = wrapped(front, len);
        let taken: Vec<u32> = queue.drain(1..3).rev().collect();
        queue.drain(2..3);
        println!("{taken:?} {:?} {queue:?}", queue.split_off(1));
    }

    let mut queue: VecDeque<Loud> = wrapped(0, 6).into_iter().map(Loud).collect();
    queue.rotate_left(2);
    queue.drain(1..5).next_back();
    drop(queue);
    println!();
}

fn lists() {
    for cut in [0, 1, 4, 5] {
        let mut front: LinkedList<u32> = (0..5).collect();
        let mut list = front.split_off(cut);
        list.append(&mut front);

        let mut rest = list.iter_mut();
        if let (Some(first), Some(last)) = (rest.next(), rest.next_back()) {
            std::mem::swap(first, last);
        }
        let backward: Vec<&u32> = list.iter().rev().collect();
        println!("{list:?} {backward:?} {front:?} {:?}", list.cmp(&(2..9).collect()));
    }

    let mut list = LinkedList::new();
    list.push_back(Loud(1));
    list.push_front(Loud(0));
    drop(list);
    println!();
}

fn main() {
    rings();
    lists();
}
