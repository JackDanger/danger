// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

macro_rules! orders {
    ($($a:expr, $b:expr;)*) => {$(
        println!("{} {} {} {} {} {}", $a < $b, $a <= $b, $a > $b, $a >= $b, $a == $b, $a != $b);
    )*};
}

#[inline(never)]
fn doubles(x: f64) -> (bool, bool) {
    (x == x, x != x)
}

#[inline(never)]
fn singles(x: f32) -> (bool, bool) {
    (x == x, x != x)
}

fn main() {
    orders! {
        0.25f64, 0.75f64;
        0.75f64, 0.25f64;
        -0.0f64, 0.0f64;
        -1.5f64, -2.5f64;
        f64::NAN, 1.0f64;
        1.0f64, f64::NAN;
        f64::NAN, f64::NAN;
        f64::INFINITY, f64::MAX;
        f64::NEG_INFINITY, f64::INFINITY;
        f64::MIN_POSITIVE, 5e-324f64;
        0.25f32, 0.75f32;
        -0.0f32, 0.0f32;
        -1.5f32, -2.5f32;
        f32::NAN, 1.0f32;
        1.0f32, f32::NAN;
        f32::INFINITY, f32::INFINITY;
    }
    for bits in [
        0,
        1,
        1 << 63,
        0x7FF0 << 48,
        0xFFF0 << 48,
        0x7FF8 << 48,
        (0x7FF0 << 48) + 1,
        u64::MAX,
    ] {
        println!("{:?}", doubles(black_box(f64::from_bits(bits))));
    }
    for bits in [
        0,
        1,
        1 << 31,
        0x7F80 << 16,
        0xFF80 << 16,
        0x7FC0 << 16,
        (0x7F80 << 16) + 1,
        u32::MAX,
    ] {
        println!("{:?}", singles(black_box(f32::from_bits(bits))));
    }
    println!("{} {}", black_box(2.0f64).clamp(0.25, 0.75), black_box(f32::NAN).clamp(-1.0, 1.0));
}
