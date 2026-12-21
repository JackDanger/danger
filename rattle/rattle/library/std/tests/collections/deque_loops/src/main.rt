// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The status follows only from the contracts of indexing, iterators, conversions and `drain`.

#![total]

use std::collections::{LinkedList, VecDeque};

fn at(queue: &VecDeque<u8>, index: usize) -> u8
    requires { index < length queue.now }
{
    queue[index]
}

fn indexed() -> u8
    ensures { result ≡ 7 }
{
    let mut queue = VecDeque::<u8>::from([1u8, 2, 3]);
    queue[1] = 7;
    at(&queue, 2);
    queue[1]
}

fn both_ends() -> u8
    ensures { result ≡ 4 }
{
    let queue = VecDeque::<u8>::from([1u8, 2, 3]);
    let mut items = queue.iter();
    let (Some(first), Some(last)) = (items.next(), items.next_back()) else { return 0 };
    if items.len() == 1 { *first + *last } else { 0 }
}

fn lent() -> u8
    ensures { result ≡ 9 }
{
    let mut queue = VecDeque::<u8>::from([1u8, 2]);
    {
        let mut items = queue.iter_mut();
        let Some(first) = items.next() else { return 0 };
        *first = 9;
    }
    let elements = Vec::<u8>::from(queue);
    elements[0]
}

fn drained() -> u8
    ensures { result ≡ 6 }
{
    let mut queue = VecDeque::<u8>::from([1u8, 2, 3, 4]);
    let Some(taken) = queue.drain(1..3).next() else { return 0 };
    taken + queue[1]
}

fn linked() -> u8
    ensures { result ≡ 16 }
{
    let list = LinkedList::<u8>::from([5u8, 16]);
    if !list.contains(&16) {
        return 0;
    }
    let Some(last) = list.into_iter().next_back() else { return 0 };
    last
}

/// These end, whatever the queue holds.
fn loops(queue: &VecDeque<u8>, list: &LinkedList<u8>) -> bool {
    queue.iter().any(|item| *item == 0) || list.iter().rev().any(|item| *item == 0)
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    loops(&VecDeque::new(), &LinkedList::new());
    indexed() + both_ends() + lent() + drained() + linked()
}
