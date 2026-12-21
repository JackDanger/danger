// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks of lanes, casts that keep the bits and exact arithmetic agree with scalar code.

#![dialect(Rust)]

use std::array::from_fn;
use std::simd::ToBytes;
use std::simd::prelude::*;

fn blocks() {
    let words = i32x8::from_array(from_fn(|i| i as i32 - 3));
    assert!(words.extract::<0, 8>() == words);
    assert!(words.extract::<3, 4>().to_array() == [0, 1, 2, 3]);
    assert!(words.extract::<7, 1>()[0] == 4);

    let table = u8x64::from_array(from_fn(|i| 100 + i as u8));
    let order = u8x64::from_array(from_fn(|i| (i * 37 % 41) as u8));
    let lane = |size: usize, i: usize| {
        let index = order[i] as usize;
        if index < size {
            table[i / size * size + index]
        } else {
            0
        }
    };
    assert!(table.swizzle_dyn_within::<1>(order).to_array() == from_fn(|i| lane(1, i)));
    assert!(table.swizzle_dyn_within::<16>(order).to_array() == from_fn(|i| lane(16, i)));
    assert!(table.swizzle_dyn_within::<64>(order) == table.swizzle_dyn(order));
}

fn bits() {
    let all = u8x16::from_array(from_fn(|i| 0x78 + i as u8));
    assert!(all.cast_signed().to_array() == from_fn(|i| all[i] as i8));
    assert!(all.cast_signed().cast_unsigned() == all && all.to_le_bytes() == all);

    let (halves, words, wide) = (
        i16x8::from_le_bytes(all),
        i32x4::from_le_bytes(all),
        i64x2::from_le_bytes(all),
    );
    assert!(halves[0] == 0x7978 && halves[4] == 0x8180u16 as i16);
    assert!(words[3] == 0x8786_8584u32 as i32 && wide[1] < 0);
    assert!(halves.to_le_bytes() == all && words.to_le_bytes() == all && wide.to_le_bytes() == all);
    assert!(i8x16::from_le_bytes(all).to_le_bytes() == all);
}

macro_rules! exact {
    ($($T:ident)*) => {$(
        let ends = Simd::<$T, 4>::from_array([$T::MIN, $T::MAX - 1, $T::MIN + 1, 5]);
        let one = Simd::<$T, 4>::splat(1);
        let up = ends.strict_add(one);
        assert!(up.to_array() == [$T::MIN + 1, $T::MAX, $T::MIN + 2, 6]);
        assert!(up.strict_sub(one) == ends);
    )*};
}

fn main() {
    blocks();
    bits();
    exact!(u8 u16 u32 u64 i8 i16 i32 i64);
}
