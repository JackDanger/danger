// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `as` from each float to each number, at the ends of each range and around them.

use std::hint::black_box;

macro_rules! show {
    ($x:expr) => {{
        let x = black_box($x);
        print!("{} {} {} {} {} {} ", x as u8, x as u16, x as u32, x as u64, x as usize, x as u128);
        print!("{} {} {} {} {} {} ", x as i8, x as i16, x as i32, x as i64, x as isize, x as i128);
        println!("{:?} {:?}", x as f32, x as f64);
    }};
}

const CONSTANT: (u8, i64, u128, i128, usize) =
    (300.5f64 as u8, -1e30f64 as i64, 1e30f32 as u128, -1e25f64 as i128, -2.0f32 as usize);

fn main() {
    let doubles = [0.0, 5e-324, 0.9999999999999999, 1.5, 123456.789, f64::MAX, f64::INFINITY, f64::NAN];
    for x in doubles {
        show!(x);
        show!(-x);
        show!(x as f32);
        show!(-x as f32);
    }
    show!(f32::MAX);
    show!(f32::from_bits(0x7f80_0001));
    show!(f64::from_bits(0xfff0_0000_0000_0001));

    for exponent in [7, 8, 15, 16, 31, 32, 63, 64, 127, 128] {
        let power = f64::from_bits(1023 + exponent << 52);
        for x in [power.next_down(), power, power.next_up(), power + 1.0] {
            show!(x);
            show!(-x);
        }
        let power = power as f32;
        for x in [power.next_down(), power] {
            show!(x);
            show!(-x);
        }
    }

    // Every exponent and sign, with many significands.
    let (mut bits, mut digest) = (1u64, 0u128);
    for _ in 0..5000 {
        bits = bits.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let x = f64::from_bits(bits & !(0x7ff << 52) | (1010 + (bits >> 20) % 150) << 52);
        let y = f32::from_bits((bits >> 32) as u32);
        for part in [x as u8 as u128, x as i16 as u128, x as u32 as u128, x as u64 as u128, x as i64 as u128,
            x as u128, x as i128 as u128, y as i8 as u128, y as u16 as u128, y as i32 as u128, y as u64 as u128,
            y as isize as u128, y as u128, y as i128 as u128] {
            digest = digest.wrapping_mul(31) ^ part;
        }
    }
    println!("{digest:x} {CONSTANT:?}");
}
