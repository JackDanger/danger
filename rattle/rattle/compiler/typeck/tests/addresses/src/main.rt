// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer's cast to `usize` gives its address, and exposes it for the cast back.

fn main() -> u8 {
    let mut pair = [0u32, 0];
    let first = &raw const pair[0] as usize;
    let second = &raw mut pair[1] as usize;

    unsafe { *(second as *mut u32) = 7 };
    (second - first) as u8 * 10 + pair[1] as u8
}
