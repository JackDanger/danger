// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A value that a constant borrows is never dropped, so it may have a destructor.

use std::cell::Cell;

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        panic!("dropped");
    }
}

const ALL: &[Loud] = &[Loud(1), Loud(30)];
const TWICE: &Loud = &&Loud(8);
const FIELD: &u8 = &Loud(4).0;
const CELLS: &Vec<Cell<u8>> = &Vec::new();
static TEXT: Option<&String> = Some(&String::new());

fn no_bytes() -> &'static Vec<u8> {
    const { &Vec::new() }
}

fn main() -> u8 {
    assert!(CELLS.is_empty() && TEXT.unwrap().is_empty() && no_bytes().is_empty());
    ALL[1].0 + TWICE.0 + *FIELD
}
