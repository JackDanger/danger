// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The moves that run as shuffles agree with scalar code, at each type that has them.

#![dialect(Rust)]

use std::array::from_fn;
use std::simd::prelude::*;

macro_rules! rotations {
    ($a:ident $all:ident $N:literal: $($by:literal)*) => {$(
        assert!($a.rotate_elements_left::<$by>().to_array() == from_fn(|i| $all[(i + $by) % $N]));
        assert!($a.rotate_elements_right::<$by>().to_array() == from_fn(|i| $all[(i + 32 - $by) % $N]));
    )*};
}

macro_rules! shuffled {
    ($($T:ident $N:literal),*) => {$({
        let all: [$T; 2 * $N] = from_fn(|i| (i + 1) as $T);
        let (a, b) = (Simd::<$T, $N>::from_slice(&all), Simd::<$T, $N>::from_slice(&all[$N..]));

        assert!(a.reverse().to_array() == from_fn(|i| all[$N - 1 - i]));
        rotations!(a all $N: 0 1 2 4 8 16 31);
        let (low, high) = a.interleave(b);
        assert!(low.to_array() == from_fn(|i| all[i / 2 + i % 2 * $N]));
        assert!(high.to_array() == from_fn(|i| all[($N + i) / 2 + i % 2 * $N]));
        let (even, odd) = a.deinterleave(b);
        assert!(even.to_array() == from_fn(|i| all[2 * i]));
        assert!(odd.to_array() == from_fn(|i| all[2 * i + 1]));
    })*};
}

fn main() {
    shuffled!(u8 16, i8 16, u8 32, i8 32, u16 8, i16 8, u16 16, i16 16);
    shuffled!(u32 4, i32 4, f32 4, u64 2, i64 2, usize 2, f64 2);
}
