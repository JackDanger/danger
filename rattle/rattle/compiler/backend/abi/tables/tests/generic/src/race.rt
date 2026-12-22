// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Four threads build the same tables at once, by polymorphic recursion.

use core::mem::size_of;
use std::thread;

fn descend<T>(levels: usize) -> usize {
    if levels == 0 {
        return 0;
    }
    size_of::<Option<T>>() + descend::<(u8, T)>(levels - 1)
}

fn on_two_threads() -> bool {
    let (first, second) = thread::join(|| descend::<u8>(100), || descend::<u8>(100));
    first == 5150 && second == 5150
}

pub fn pass() -> bool {
    let (first, second) = thread::join(|| on_two_threads(), || on_two_threads());
    first && second
}
