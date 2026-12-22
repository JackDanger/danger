// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over chunks that are lent end, with no measure by hand.
#![total]

fn from_the_front(bytes: &mut [u8]) {
    for chunk in bytes.chunks_mut(3) {
        chunk.reverse();
    }
    for chunk in bytes.chunks_exact_mut(2) {
        chunk.reverse();
    }
}

fn from_the_back(bytes: &mut [u8]) {
    for chunk in bytes.rchunks_mut(3) {
        chunk.reverse();
    }
    for chunk in bytes.rchunks_exact_mut(2) {
        chunk.reverse();
    }
}

fn reversed(bytes: &mut [u8]) {
    bytes.chunks_mut(3).rev().for_each(|chunk| chunk.reverse());
    bytes
        .chunks_exact_mut(2)
        .rev()
        .for_each(|chunk| chunk.reverse());
    bytes.rchunks_mut(3).rev().for_each(|chunk| chunk.reverse());
    bytes
        .rchunks_exact_mut(2)
        .rev()
        .for_each(|chunk| chunk.reverse());
}

#[partial]
fn main() -> u8 {
    let (mut one, mut other) = ([1, 2, 3, 4, 5], [1, 2, 3, 4, 5]);
    from_the_front(&mut one);
    from_the_back(&mut one);
    reversed(&mut other);
    if one == [3, 4, 2, 5, 1] && one == other {
        0
    } else {
        1
    }
}
