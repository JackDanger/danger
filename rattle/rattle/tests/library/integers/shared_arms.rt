// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

#[inline(never)]
fn dense(x: u8) -> bool {
    matches!(x, 40 | 2 | 4 | 6 | 8 | 10 | 12 | 13 | 14 | 16 | 255 | 0)
}

#[inline(never)]
fn sparse(x: u32) -> u64 {
    match x {
        1 | 80 | 29 | 640 | 113 | 1760 | 253 | 344 => 3,
        5 | 9 | 12 | 13 | 14 => 4,
        2 => 8,
        700 | 15 => 1,
        _ => 1,
    }
}

#[inline(never)]
fn signed(x: i64) -> u64 {
    match x {
        -3 | -2 | i64::MIN | 7 | 8 => 10,
        9 | 10 | 11 | i64::MAX | -1 => 20,
        _ => 30,
    }
}

fn main() {
    let mut total = 0u64;
    for high in [0u64, 1 << 32, 1 << 63, (1 << 63) - 2000, u64::MAX - 1999] {
        for low in 0..2000 {
            let x = black_box(high + low);
            let all = dense(x as u8) as u64 + sparse(x as u32) + signed(x as i64);
            total = total.wrapping_mul(31).wrapping_add(all);
        }
    }
    println!("{total}");
}
