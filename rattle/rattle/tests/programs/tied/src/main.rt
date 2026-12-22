// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two threads each use a cell of their own, through a bound.

use std::cell::Cell;

trait Latest {
    fn swap(&self, new: u32) -> u32;
}

impl Latest for Cell<u32> {
    fn swap(&self, new: u32) -> u32 {
        self.replace(new)
    }
}

fn swap_twice<T: Latest>(latest: &T, first: u32) -> u32 {
    latest.swap(first);
    latest.swap(0)
}

fn round_trip(number: u32) -> u32 {
    swap_twice(&Cell::new(0), number)
}

fn main() -> u8 {
    let (theirs, mine) = std::thread::join(|| round_trip(40), || round_trip(2));
    if theirs == 40 && mine == 2 { 42 } else { 1 }
}
