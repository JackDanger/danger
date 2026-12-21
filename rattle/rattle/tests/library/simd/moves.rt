// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each way of moving, loading or storing lanes agrees with scalar code.

#![dialect(Rust)]

use std::array::from_fn;
use std::simd::ToBytes;
use std::simd::prelude::*;

macro_rules! moves {
    ($($name:ident $T:ident $M:ident $N:literal;)*) => {$(
        fn $name() {
            let all: [$T; 2 * $N] = from_fn(|i| (i + 1) as $T);
            let (a, b) = (Simd::<$T, $N>::from_slice(&all), Simd::<$T, $N>::from_slice(&all[$N..]));

            assert!(a.reverse().to_array() == from_fn(|i| all[$N - 1 - i]));
            assert!(a.rotate_elements_left::<67>().to_array() == from_fn(|i| all[(i + 67) % $N]));
            assert!(a.rotate_elements_left::<3>().rotate_elements_right::<67>() == a);
            assert!(a.rotate_elements_right::<0>() == a);
            assert!(a.resize::<4>(b[0]).to_array() == from_fn(|i| all[i.min($N)]));

            let (low, high) = a.interleave(b);
            assert!(low.to_array() == from_fn(|i| all[i / 2 + i % 2 * $N]));
            assert!(high.to_array() == from_fn(|i| all[($N + i) / 2 + ($N + i) % 2 * $N]));
            let (even, odd) = low.deinterleave(high);
            assert!(even == a && odd == b);

            let enable = Mask::<$M, $N>::from_bitmask(0x5555_5555_5555_5555);
            let indices = Simd::<usize, $N>::from_array(from_fn(|i| 3 * i % ($N + 2)));
            for len in [0, $N - 1, $N, $N + 1] {
                let slice = &all[..len];
                let lane = |is_enabled: bool, index: usize, i: usize| {
                    if is_enabled && index < len { all[index] } else { b[i] }
                };
                assert!(Simd::load_or(slice, b).to_array() == from_fn(|i| lane(true, i, i)));
                assert!(Simd::load_select(slice, enable, b).to_array() == from_fn(|i| lane(i % 2 == 0, i, i)));
                assert!(Simd::gather_or(slice, indices, b).to_array() == from_fn(|i| lane(true, indices[i], i)));

                let mut stored = b.to_array();
                a.store_select(&mut stored[..len.min($N)], enable);
                assert!(stored == from_fn(|i| lane(i % 2 == 0, i, i)));
            }
        }
    )*};
}

moves! {
    one_lane i64 i64 1;
    floats f32 i32 4;
    halves i16 i16 8;
    most_lanes u8 i8 64;
}

fn bytes() {
    let all = u8x16::from_array(from_fn(|i| 0xf0 + i as u8));
    let (halves, words, wide) = (u16x8::from_le_bytes(all), u32x4::from_le_bytes(all), u64x2::from_le_bytes(all));

    assert!(halves[1] == 0xf3f2 && words[3] == 0xfffe_fdfc && wide[0] == 0xf7f6_f5f4_f3f2_f1f0);
    assert!(halves.to_le_bytes() == all && words.to_le_bytes() == all && wide.to_le_bytes() == all);
}

fn main() {
    one_lane();
    floats();
    halves();
    most_lanes();
    bytes();
}
