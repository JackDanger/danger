// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A user's `eq` between a scalar and another type is called in turn, on either side.

use std::cell::Cell;

thread_local! {
    static CALLS: Cell<usize> = Cell::new(0);
}

#[derive(Clone, Copy)]
struct Mine(u8);

impl PartialEq<Mine> for u8 {
    fn eq(&self, other: &Mine) -> bool {
        CALLS.with(|calls| calls.set(calls.get() + 1));
        *self == other.0
    }
}

impl PartialEq<u8> for Mine {
    fn eq(&self, other: &u8) -> bool {
        CALLS.with(|calls| calls.set(calls.get() + 1));
        self.0 == *other
    }
}

fn main() {
    let (bytes, mut mine) = (vec![1u8; 200], vec![Mine(1); 200]);
    mine[50] = Mine(2);
    let calls = || CALLS.with(|calls| calls.replace(0));
    println!("{} {}", bytes[..] == mine[..], calls());
    println!("{} {}", mine[..] == bytes[..], calls());
    println!("{} {}", bytes == mine, calls());
}
