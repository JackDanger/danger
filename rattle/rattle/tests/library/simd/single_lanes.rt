// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Single lanes of a vector that is also used whole.

#![dialect(Rust)]

use std::hint::black_box;
use std::ops::Add;
use std::simd::prelude::*;

/// Its bytes differ, and both signs come up at every width.
fn scrambled(index: usize) -> u64 {
    black_box(0xC3A5_87D9_E16B_F24Du64).wrapping_mul(index as u64 + 1)
}

/// The first and last lanes of each half, against an array that takes the same steps.
macro_rules! follows_an_array {
    ($($V:ident $T:ident $from:ident $Wide:ident $add:ident [$($lane:literal)*];)*) => {$({
        #[inline(never)]
        fn follow(mut plain: [$T; $V::LEN], step: $T) {
            let mut vector = $V::from_array(plain);
            for _ in 0..black_box(3) {
                $(assert!(vector[$lane] as $Wide == black_box(&plain)[$lane] as $Wide);)*
                vector += $V::splat(step);
                plain = plain.map(|it| $T::$add(it, step));
            }
            $(assert!(vector[$lane] as $Wide == black_box(&plain)[$lane] as $Wide);)*
            assert!(vector == $V::from_array(plain));
        }
        follow(std::array::from_fn(|it| scrambled(it) as $from as $T), scrambled(40) as $from as $T);
    })*};
}

#[inline(never)]
fn stored_on_both_ways(start: i16x8, doubles: bool) -> (i64, i64, i16x8) {
    let mut vector = start;
    let before = vector[4] as i64;
    if doubles {
        vector += vector;
    } else {
        vector = -vector;
    }
    (before, vector[4] as i64, vector ^ start)
}

#[inline(never)]
fn written(start: u32x4, lane: u32) -> (u32, u32, u32x4) {
    let mut vector = start + start;
    vector[2] = lane;
    (vector[2], vector[3], vector + start)
}

#[inline(never)]
fn written_in_a_loop(start: u16x16, rounds: u16) -> (u16, u16, u16x16) {
    let mut vector = start;
    for round in 0..rounds {
        vector += start;
        vector[11] = round;
    }
    (vector[11], vector[12], vector)
}

#[inline(never)]
fn picked(start: f64x4, lane: usize) -> (f64, f64, f64x4) {
    let vector = start * start;
    (vector[lane], vector[1], vector + start)
}

#[inline(never)]
fn negate(vector: &mut i8x16) {
    *vector = -*vector;
}

#[inline(never)]
fn lent(start: i8x16) -> (i8, i8, i8x16) {
    let mut vector = start + start;
    let before = vector[8];
    negate(&mut vector);
    (before, vector[8], vector + start)
}

/// These bytes are in both halves.
#[inline(never)]
fn across_the_middle(start: u8x16) -> (u32, u8, u8x16) {
    let vector = start + start;
    let bytes: [u8; 4] = vector.as_array()[6..10].try_into().unwrap();
    (u32::from_le_bytes(bytes), vector[9], vector + start)
}

fn main() {
    follows_an_array! {
        u8x16 u8 u8 i64 wrapping_add [0 7 8 15];
        i8x16 i8 i8 i64 wrapping_add [0 7 8 15];
        u16x8 u16 u16 i64 wrapping_add [0 3 4 7];
        i16x8 i16 i16 i64 wrapping_add [0 3 4 7];
        u32x4 u32 u32 i64 wrapping_add [0 1 2 3];
        i32x4 i32 i32 i64 wrapping_add [0 1 2 3];
        u64x2 u64 u64 u64 wrapping_add [0 1];
        i64x2 i64 i64 i64 wrapping_add [0 1];
        f32x4 f32 i32 f64 add [0 1 2 3];
        f64x2 f64 i64 f64 add [0 1];
        u8x32 u8 u8 i64 wrapping_add [0 7 8 15 16 23 24 31];
        i8x32 i8 i8 i64 wrapping_add [0 7 8 15 16 23 24 31];
        u16x16 u16 u16 i64 wrapping_add [0 3 4 7 8 11 12 15];
        i16x16 i16 i16 i64 wrapping_add [0 3 4 7 8 11 12 15];
        u32x8 u32 u32 i64 wrapping_add [0 1 2 3 4 5 6 7];
        i32x8 i32 i32 i64 wrapping_add [0 1 2 3 4 5 6 7];
        u64x4 u64 u64 u64 wrapping_add [0 1 2 3];
        i64x4 i64 i64 i64 wrapping_add [0 1 2 3];
        f32x8 f32 i32 f64 add [0 1 2 3 4 5 6 7];
        f64x4 f64 i64 f64 add [0 1 2 3];
    }

    let shorts = black_box(i16x8::from_array([1, 2, 3, 4, -300, 6, 7, 8]));
    assert!(stored_on_both_ways(shorts, true) == (-300, -600, (shorts + shorts) ^ shorts));
    assert!(stored_on_both_ways(shorts, false) == (-300, 300, -shorts ^ shorts));

    let words = black_box(u32x4::from_array([10, 20, 30, 40]));
    assert!(written(words, 9) == (9, 80, u32x4::from_array([30, 60, 39, 120])));

    let (eleventh, twelfth, all) = written_in_a_loop(black_box(u16x16::splat(500)), 4);
    assert!((eleventh, twelfth) == (3, 2500) && all.reduce_sum() == 15 * 2500 + 3);

    let halves = black_box(f64x4::from_array([0.5, -1.5, 2.5, -3.5]));
    let sums = f64x4::from_array([0.75, 0.75, 8.75, 8.75]);
    assert!(picked(halves, 3) == (12.25, 2.25, sums) && picked(halves, 0) == (0.25, 2.25, sums));

    let bytes = black_box(i8x16::from_array(std::array::from_fn(|it| it as i8)));
    assert!(lent(bytes) == (16, -16, -bytes));

    let bytes = black_box(u8x16::from_array(std::array::from_fn(|it| it as u8)));
    assert!(across_the_middle(bytes) == (0x1210_0E0C, 18, bytes + bytes + bytes));
}
