// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::ops::IndexMut;

fn clear(bytes: &mut [u8], position: usize) {
    *<[u8]>::index_mut(bytes, position) = 0;
}

fn main() -> u8 {
    clear(&mut [1, 2], 2);
    0
}
