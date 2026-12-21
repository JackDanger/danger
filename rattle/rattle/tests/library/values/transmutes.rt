// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;
use std::mem::{MaybeUninit, transmute};

#[inline(never)]
fn scalars(x: u64) -> u64 {
    unsafe {
        let bytes: [u8; 8] = transmute(x);
        let halves: [u16; 2] = transmute(x as i32);
        let float: f32 = transmute(x as u32 & 0x3FFF_FFFF);
        let back: u32 = transmute(float);
        let signed: i8 = transmute(x as u8);
        let parts: [u32; 2] = transmute(x as f64);
        bytes[5] as u64 + halves[1] as u64 + back as u64 + (signed as u64 >> 1) + parts[1] as u64
    }
}

#[inline(never)]
fn words(x: u64) -> u64 {
    unsafe {
        let bytes: [u8; 24] = transmute([x, !x, x >> 3]);
        let wide: u128 = transmute([x, 7]);
        let odd: [u8; 3] = transmute([[x as u8], [1], [2]]);
        let empty: [u8; 0] = transmute(());
        bytes[17] as u64 + (wide >> 60) as u64 + odd[0] as u64 + empty.len() as u64
    }
}

#[inline(never)]
fn memory(x: u64) -> u64 {
    unsafe {
        let mut source = [x; 9];
        let halves: [u32; 18] = transmute(source);
        source[0] = 1;
        let mut same: [u64; 9] = transmute(source);
        same = transmute(same);
        let mut blank: [MaybeUninit<u64>; 9] = transmute(MaybeUninit::<[u64; 9]>::uninit());
        blank[8].write(x);
        halves[1] as u64 + same[0] + blank[8].assume_init()
    }
}

fn main() {
    let mut total = 0u64;
    for x in [0u64, 1, 0x80, 0x8000_0000, 0x0123_4567_89AB_CDEF, u64::MAX >> 2] {
        let x = black_box(x);
        total = total.wrapping_mul(31) ^ scalars(x) ^ words(x).rotate_left(9) ^ memory(x);
    }
    println!("{total}");
}
