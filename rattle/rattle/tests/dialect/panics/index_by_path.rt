// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::ops::Index;

fn index(bytes: &[u8], position: usize) -> u8 {
    *<[u8]>::index(bytes, position)
}

fn main() -> u8 {
    index(&[1, 2], 2)
}
