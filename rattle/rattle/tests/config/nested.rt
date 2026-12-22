// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code builds a type that nests 300 deep, which is more than the default limit.

use core::mem::size_of;

fn wrap<T>(depth: u32) -> usize {
    if depth == 0 {
        size_of::<T>()
    } else {
        wrap::<(u8, T)>(depth - 1)
    }
}

fn main() -> u8 {
    if wrap::<u8>(300) == 301 { 0 } else { 1 }
}
