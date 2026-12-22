// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate that lists its targets knows that a `usize` has 64 bits.

#![targets("x86_64-linux")]

static STEP: isize = -3;

fn half(n: usize) -> usize
    ensures { result ≤ n }
{
    n / 2
}

fn as_word(n: u64) -> usize
    ensures { result ≡ n }
{
    n as usize
}

#[never_panics]
fn in_bytes(sectors: u32) -> usize {
    sectors as usize * 512
}

fn main() -> u8 {
    (half(as_word(6)) < in_bytes(1) && STEP < 0) as u8
}
