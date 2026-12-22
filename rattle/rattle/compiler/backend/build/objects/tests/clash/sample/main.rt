// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! These two pairs of arguments hash alike, so their copies would share an id.

#[inline(never)]
fn f<const A: usize, const B: usize>() -> usize {
    A ^ (B << 32)
}

fn main() -> u8 {
    (f::<125077, 3151596>() ^ f::<4093052, 1897760>()) as u8
}
