// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Removing elements doesn't abort, even if the heap is full.

#[total]
pub fn remove_front(all: &mut Vec<u32>, count: usize)
    requires { count ≤ length all.old }
    ensures { all.new ≡ drop count all.old }
{
    all.drain(0..count);
}

#[total]
pub fn take_last(all: &mut Vec<u32>) -> Option<u32> {
    let len = all.len();
    all.drain(0..len).next_back()
}

pub fn take_first_odd(all: &mut Vec<u32>) -> Option<u32> {
    let len = all.len();
    all.extract_if(0..len, |item: &mut u32| *item % 2 == 1)
        .next()
}
