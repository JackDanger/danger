// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that nests past the limit aborts the program.

use core::mem::size_of;

fn descend<T>(levels: usize) -> usize {
    if levels == 0 { size_of::<T>() } else { descend::<(u8, T)>(levels - 1) }
}

fn main() -> u8 {
    descend::<u8>(10_000) as u8
}
