// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A constant binds the rest of an array.

const FRONT: u8 = {
    let [first, rest @ ..] = [1u8, 2, 3];
    first + rest[1]
};
const BACK: [u8; 2] = match [1u8, 2, 3] {
    [rest @ .., _] => rest,
};
const ALL: [u8; 3] = {
    let [all @ ..] = [1u8, 2, 3];
    all
};
const NONE: [u8; 0] = {
    let [_, none @ ..] = [1u8];
    none
};
const LENT: &[u16; 2] = {
    let [_, middle @ .., _] = &[1u16, 2, 3, 4];
    middle
};
const CHANGED: [u8; 3] = {
    let mut array = [1u8, 2, 3];
    let [first, rest @ ..] = &mut array;
    rest[1] = *first;
    *first = 9;
    array
};

const fn sum(array: [u8; 3]) -> u8 {
    let [first, rest @ ..] = array;
    first + rest[0] + rest[1]
}

const SUM: u8 = sum([1, 2, 3]);

fn main() {
    println!("{FRONT} {BACK:?} {ALL:?} {NONE:?} {LENT:?} {CHANGED:?} {SUM} {}", sum([4, 5, 6]));
}
