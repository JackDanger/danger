// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hash::{Hash, Hasher};

/// A `usize` doesn't go through `write_u64`.
struct Wide;

impl Hasher for Wide {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        println!("write {bytes:?}");
    }

    fn write_u64(&mut self, number: u64) {
        println!("write_u64 {number}");
    }
}

/// An `isize` goes through `write_usize`.
struct Word;

impl Hasher for Word {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        println!("write {bytes:?}");
    }

    fn write_usize(&mut self, number: usize) {
        println!("write_usize {number}");
    }
}

fn write_each<H: Hasher>(hasher: &mut H) {
    7usize.hash(hasher);
    (-7isize).hash(hasher);
    (-7i64).hash(hasher);
}

fn main() {
    write_each(&mut Wide);
    write_each(&mut Word);
}
