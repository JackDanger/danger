// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

macro_rules! by_each {
    ($x:expr, $($divisor:literal),*) => {{
        let mut total = 0u64;
        $(total = total.wrapping_mul(31).wrapping_add($x / $divisor) ^ ($x % $divisor);)*
        total
    }};
}

#[inline(never)]
fn divided(x: u64) -> u64 {
    let small = by_each!(x, 3, 7, 10, 19, 641, 1_000_000_000, 4_294_967_297);
    let large = by_each!(x, 0x7FFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0001, 0xFFFF_FFFF_FFFF_FFFF);
    small.rotate_left(9) ^ large
}

fn main() {
    let mut total = 0u64;
    for shift in 0..64 {
        let power = 1u64 << shift;
        for x in [power - 1, power, power + 1, u64::MAX - power, u64::MAX >> shift] {
            total = total.wrapping_mul(31).wrapping_add(divided(black_box(x)));
        }
    }
    println!("{total}");
}
