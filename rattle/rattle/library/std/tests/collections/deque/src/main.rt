// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The status follows only from the contracts of a queue, which gives its elements back in order.

#![total]

use std::collections::VecDeque;

fn main() -> u8
    ensures { result ≡ 21 }
{
    let mut queue = VecDeque::new();
    queue.push_back(1u8);
    queue.push_back(2);
    let Some(first) = queue.pop_front() else { return 0 };

    queue.push_back(3);
    let Some(second) = queue.pop_front() else { return 0 };
    if queue.len() != 1 {
        return 0;
    }
    10 * second + first
}
