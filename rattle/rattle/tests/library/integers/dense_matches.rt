// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

macro_rules! matched {
    ($x:expr, $($key:literal),*) => {
        match $x {
            $($key => ($key as i64 as u64).wrapping_mul(0x9E37_79B9).rotate_left(7),)*
            _ => 1,
        }
    };
}

#[derive(Clone, Copy)]
enum Gaps {
    A = 2,
    B = 3,
    C = 5,
    D = 6,
    E = 7,
    F = 9,
    G = 10,
    H = 11,
    I = 13,
}

#[inline(never)]
fn rising(x: u64) -> u64 {
    matched!(x, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9)
        ^ matched!(x as u8, 246, 248, 249, 250, 251, 252, 254, 255)
}

#[inline(never)]
fn falling(x: u32) -> u64 {
    matched!(x, 109, 108, 107, 105, 104, 103, 101, 100, 0x7FFF_FFFF, 0x8000_0000)
}

#[inline(never)]
fn signed(x: i32) -> u64 {
    matched!(x, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8)
        ^ matched!(x as i8, -9, -8, -7, -6, -5, -4, -3, -2)
}

#[inline(never)]
fn shared(x: char) -> u64 {
    match x {
        'j' | 'a' => 10,
        'b' | 'c' | 'd' => 20,
        'e' => 30,
        'g' | 'h' => 40,
        'i' => 1,
        _ => 1,
    }
}

#[inline(never)]
fn complete(x: Gaps, a: u64) -> u64 {
    match x {
        Gaps::I => a + 1,
        Gaps::A => a * 3,
        Gaps::B => a ^ 5,
        Gaps::C => a >> 1,
        Gaps::D => a << 1,
        Gaps::E => a | 8,
        Gaps::F => a & 6,
        Gaps::G => a / 3,
        Gaps::H => a % 5,
    }
}

fn main() {
    let mut total = 0u64;
    for high in [
        0u64,
        1 << 8,
        0x7FFF_FF00,
        1 << 31,
        0xFFFF_FF00,
        1 << 32,
        u64::MAX << 8,
    ] {
        for low in 0..256 {
            let x = black_box(high + low);
            let letter = shared(char::from(x as u8));
            let all = rising(x)
                ^ falling(x as u32).rotate_left(3)
                ^ signed(x as i32).rotate_left(5);
            total = total.wrapping_mul(31).wrapping_add(all ^ letter);
        }
    }
    let gaps = [
        Gaps::A,
        Gaps::B,
        Gaps::C,
        Gaps::D,
        Gaps::E,
        Gaps::F,
        Gaps::G,
        Gaps::H,
        Gaps::I,
    ];
    for gap in gaps {
        total = total
            .wrapping_mul(31)
            .wrapping_add(complete(black_box(gap), 77));
    }
    println!("{total}");
}
