// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::LazyCell;
use std::ops::Deref;
use std::sync::LazyLock;

struct Stack(Vec<u32>);

impl Deref for Stack {
    type Target = Vec<u32>;

    fn deref(&self) -> &Vec<u32> {
        &self.0
    }
}

fn make(value: u32) -> u32 {
    println!("making {value}");
    value
}

fn main() {
    let lock = LazyLock::new(|| make(1));
    let cell = LazyCell::new(|| make(2));
    println!("{lock:?}");

    let stack = Stack(vec![*cell + *lock, *lock + *cell]);
    println!("{lock:?} {:?}", stack.first());
}
