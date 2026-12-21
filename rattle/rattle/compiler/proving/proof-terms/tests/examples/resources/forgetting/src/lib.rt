// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that forget an `ensures*`, and pass closures that have no precondition.

use std::mem::size_of;
use std::thread;

pub fn on_a_thread() -> bool {
    thread::spawn(|| true).join()
}

pub async fn later() -> usize {
    size_of::<u8>()
}

/// Only the second call keeps its `ensures*`.
pub fn in_a_branch(is_wanted: bool) -> usize {
    let first = size_of::<u8>();
    if is_wanted {
        let second = size_of::<u16>();
        return second;
    }
    first
}

pub fn asks<F: FnOnce(u8), G: FnOnce(u8, u8)>(first: F, second: G, number: u8) -> (F, G)
    requires always { (a b : ℕ) (it : F) → F-FnOnce.pre it a × G-FnOnce.pre second (a, b) }
    requires small { number < 2 }
{
    (first, second)
}

/// Only `small` is a goal.
pub fn answers() {
    asks(|_| {}, |_, _| {}, 1);
}
