// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each call has a new type, and so builds a table.

use core::mem::size_of;

fn branch<T>(depth: u32) -> usize {
    if depth == 0 {
        size_of::<T>()
    } else {
        branch::<(u8, T)>(depth - 1) + branch::<(T, u8)>(depth - 1)
    }
}

fn main() -> u8 {
    if branch::<u8>(12) == 13 << 12 { 0 } else { 1 }
}
