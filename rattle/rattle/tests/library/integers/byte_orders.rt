// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

const SHORT: u16 = u16::from_le_bytes([0x12, 0xfe]);
const WORD: u32 = u32::from_le_bytes([1, 2, 3, 0xf4]);
const LONG: u64 = u64::from_le_bytes([1, 2, 3, 4, 5, 6, 7, 0xf8]);
const SIGNED: i32 = i32::from_be_bytes([0xff, 0, 1, 2]);
const SHORT_BYTES: [u8; 2] = 0xfe12u16.to_le_bytes();
const WORD_BYTES: [u8; 4] = 0xf403_0201u32.to_le_bytes();
const LONG_BYTES: [u8; 8] = 0xf807_0605_0403_0201u64.to_be_bytes();

macro_rules! at_each_place {
    ($bytes:ident, $($T:ident $size:literal),*) => {$(
        let mut total = 0u64;
        for start in 0..=$bytes.len() - $size {
            let mut part = [0u8; $size];
            part.copy_from_slice(&$bytes[start..start + $size]);
            let (low_first, high_first) = ($T::from_le_bytes(part), $T::from_be_bytes(part));
            let is_kept = low_first.to_le_bytes() == part && high_first.to_be_bytes() == part;
            total = total.wrapping_mul(31) ^ (low_first as u64) ^ (high_first as u64).rotate_left(7);
            total = total.wrapping_add(is_kept as u64);
        }
        println!("{} {total} {:?} {:?}", stringify!($T), $T::MAX.to_le_bytes(), $T::MIN.to_be_bytes());
    )*};
}

fn main() {
    println!("{SHORT} {WORD} {LONG} {SIGNED}");
    println!("{SHORT_BYTES:?} {WORD_BYTES:?} {LONG_BYTES:?}");

    let mut bytes = [0u8; 40];
    for index in 0..40 {
        bytes[index] = black_box((index as u8).wrapping_mul(151).wrapping_add(7));
    }
    at_each_place!(bytes, u8 1, i8 1, u16 2, i16 2, u32 4, i32 4, u64 8, i64 8, u128 16, usize 8);
}
