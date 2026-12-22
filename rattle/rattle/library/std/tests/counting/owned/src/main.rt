// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that count what a collection gives away, with no proof by hand.
#![total]

use std::collections::{LinkedList, VecDeque, vec_deque};

fn of_queues(
    queue: VecDeque<u8>,
    drain: vec_deque::Drain<'_, u8>,
    list: LinkedList<u8>,
) -> [usize; 4] {
    [
        queue.iter().count(),
        queue.into_iter().count(),
        drain.count(),
        list.into_iter().count(),
    ]
}

#[partial]
fn main() -> u8 {
    let mut queue = VecDeque::from([1, 2, 3]);
    let counts = of_queues(
        VecDeque::from([1, 2]),
        queue.drain(..1),
        LinkedList::from([1]),
    );
    if counts == [2, 2, 1, 1] { 0 } else { 1 }
}
