// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A 128-bit integer has the hash of its 16 bytes.

#![dialect(Rust)]

use std::hash::{FoldHasher, Hash, Hasher};

const VALUE: u128 = 0x900f_0e0d_0c0b_0a09_0807_0605_0403_0201;

fn main() -> u8 {
    let mut bytes = FoldHasher::default();
    bytes.write(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0x90]);

    let (mut unsigned, mut signed) = (FoldHasher::default(), FoldHasher::default());
    VALUE.hash(&mut unsigned);
    (VALUE as i128).hash(&mut signed);

    if unsigned.finish() == bytes.finish() && signed.finish() == bytes.finish() { 0 } else { 1 }
}
