// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks and struct updates that go in statics, and what a `const` block may hold.

#![dialect(Rust)]

struct Pair {
    first: u8,
    second: u8,
}

const BASE: Pair = Pair {
    first: 1,
    second: 2,
};

const fn base() -> Pair {
    BASE
}

const fn last(bytes: [u8; 64]) -> u8 {
    bytes[63]
}

fn three() -> u8 {
    3
}

fn block() -> &'static u8 {
    &{ 5 }
}

fn update() -> &'static Pair {
    &Pair { first: 5, ..BASE }
}

fn field_of_const_block() -> &'static u8 {
    &const { base() }.second
}

fn long_array_in_const_block() -> u8 {
    const {
        last([
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8,
            9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7,
            8, 9, 0, 1, 2, 3,
        ])
    }
}

fn main() {
    assert_eq!(*block(), 5);
    assert_eq!((update().first, update().second), (5, 2));
    assert_eq!(*field_of_const_block(), 2);
    assert_eq!(long_array_in_const_block(), 3);
    assert_eq!(const { [three as fn() -> u8] }[0](), 3);
}
