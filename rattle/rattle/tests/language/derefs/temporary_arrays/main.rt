// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part of a temporary array can be lent either way.

#![dialect(Rust)]

fn numbers() -> [u8; 3] {
    [1, 2, 3]
}

fn last_two() -> &'static [u8] {
    [4, 5, 6][1..].split_at(2).0
}

fn main() {
    numbers()[..2].fill(0);
    println!("{:?}", numbers()[1..].split_first_mut());
    println!("{:?}", [1u8, 2, 3][..2].iter_mut().map(|it| *it).last());
    println!("{} {:?}", numbers()[..2].len(), last_two());
}
