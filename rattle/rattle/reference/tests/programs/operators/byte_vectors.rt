// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 69

use std::simd::prelude::*;

fn first_stop(text: &[u8]) -> usize {
    let bytes = u8x32::from_slice(text);
    let controls = bytes.simd_lt(u8x32::splat(b' ')) & bytes.simd_ne(u8x32::splat(b'\n'));
    let others = bytes.simd_eq(u8x32::splat(b'{')) | u8x32::splat(b'~').simd_lt(bytes);
    (controls | others).first_set().unwrap_or(32)
}

fn main() -> u8 {
    let mut text = [b'a'; 32];
    text[1] = b'\n';
    let mut sum = first_stop(&text);
    for (index, byte) in [(20, 200), (12, b'{'), (5, 9)] {
        text[index] = byte;
        sum += first_stop(&text);
    }
    sum as u8
}
