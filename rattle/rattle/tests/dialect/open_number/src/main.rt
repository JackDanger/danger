// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A number whose type comes later fits no impl for a struct, so `max` isn't an iterator's.

#![dialect(Rust)]

use std::borrow::Borrow;

struct Keys<'a, K, Q: ?Sized>(&'a K, &'a Q);

impl<K: Borrow<Q>, Q: ?Sized> Iterator for Keys<'_, K, Q> {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        None
    }
}

fn main() -> u8 {
    let least = 0;
    least.max(0u8)
}
