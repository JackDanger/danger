// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total code can search a queue.

use std::collections::VecDeque;

fn has<T: PartialEq>(queue: &VecDeque<T>, value: &T) -> bool
    requires { queue.now ≡ [] }
    ensures { result ≡ false }
{
    queue.contains(value)
}

fn nearest(queue: &VecDeque<u8>, value: u8) -> usize
    ensures { result ≤ length queue.now }
{
    match queue.binary_search(&value) {
        Ok(index) | Err(index) => index,
    }
}

fn found(queue: &VecDeque<u8>, value: u8) -> u8
    requires { specs.IsSorted specs.nat_cmp queue.now }
    ensures { result ≡ value }
{
    match queue.binary_search(&value) {
        Ok(index) => queue[index],
        Err(_) => value,
    }
}

fn bounds(queue: &VecDeque<(u8, u8)>) -> (usize, bool, bool)
    ensures { result.0 ≤ length queue.now }
{
    let by_key = queue.binary_search_by_key(&3, |pair| pair.0);
    let by_order = queue.binary_search_by(|pair| pair.1.cmp(&3));
    (
        queue.partition_point(|pair| pair.0 < 3),
        by_key.is_ok(),
        by_order.is_ok(),
    )
}

fn without_zero_ends(queue: &mut VecDeque<u8>) -> bool {
    queue.pop_front_if(|first| *first == 0).is_some()
        & queue.pop_back_if(|last| *last == 0).is_some()
}
