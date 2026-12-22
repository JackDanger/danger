// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The status follows only from the contracts of the methods that read, lend and move a queue's elements.

#![total]

mod searching;

use std::collections::{LinkedList, VecDeque};

fn three() -> VecDeque<u8>
    ensures { result ≡ [ 1, 2, 3 ] }
{
    let mut queue = VecDeque::new();
    queue.push_back(2u8);
    queue.push_back(3);
    queue.push_front(1);
    queue
}

fn turned() -> u8
    ensures { result ≡ 2 }
{
    let mut queue = three();
    queue.rotate_left(2);
    queue.swap(0, 2);
    let Some(first) = queue.front() else { return 0 };
    *first
}

fn written() -> u8
    ensures { result ≡ 9 }
{
    let mut queue = three();
    let Some(last) = queue.back_mut() else {
        return 0
    };
    *last = 9;
    queue.rotate_right(1);
    queue.make_contiguous()[0]
}

fn removed() -> u8
    ensures { result ≡ 1 }
{
    let mut queue = three();
    queue.swap_remove_front(1);
    queue.swap_remove_back(1);
    let Some(left) = queue.get(0) else { return 0 };
    *left
}

fn linked() -> u8
    ensures { result ≡ 30 }
{
    let mut list = LinkedList::new();
    list.push_back(10u8);
    list.push_back(20);
    let Some(first) = list.front_mut() else {
        return 0
    };
    *first = 30;
    list.pop_back();
    let Some(last) = list.back() else { return 0 };
    *last
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    turned() + written() + removed() + linked()
}
