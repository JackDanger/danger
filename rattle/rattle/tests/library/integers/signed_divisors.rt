// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

macro_rules! by_each {
    ($x:expr, $($divisor:literal),*) => {{
        let mut total = 0i64;
        $(total = total.wrapping_mul(31).wrapping_add(($x / $divisor) as i64) ^ ($x % $divisor) as i64;)*
        total
    }};
}

#[inline(never)]
fn divided(x: i64) -> i64 {
    let long = by_each!(x, 1, 2, 3, 7, 10, 1024, 1_000_000_000, 0x7FFF_FFFF_FFFF_FFFF, -3);
    let half = by_each!(x as i32, 1, 2, 7, 10, 641, 0x4000_0000, 0x7FFF_FFFF, -10);
    let byte = by_each!(x as i8, 2, 3, 100, 127, -128);
    long.rotate_left(9) ^ half.rotate_left(3) ^ byte
}

fn main() {
    let mut total = 0i64;
    for shift in 0..64 {
        let power = (1u64 << shift) as i64;
        for x in [
            power.wrapping_sub(1),
            power,
            power.wrapping_add(1),
            !power,
            power.wrapping_neg(),
        ] {
            total = total.wrapping_mul(31).wrapping_add(divided(black_box(x)));
        }
    }
    println!("{total}");
}
