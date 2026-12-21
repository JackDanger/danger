// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each operation on vectors of integers agrees with scalar code, on random lanes.

#![dialect(Rust)]

use std::simd::prelude::*;

const ROUNDS: u32 = 8;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        self.0 ^ self.0 >> 29
    }

    /// Half of these are near 0 or a limit, so that lanes are often equal and often overflow.
    fn lane(&mut self, bits: u32) -> u64 {
        let near = self.next() >> 62;
        match self.next() >> 62 {
            0 => near.wrapping_sub(2),
            1 => (1u64 << (bits - 1)).wrapping_add(near).wrapping_sub(2),
            _ => self.next(),
        }
    }
}

macro_rules! lanes {
    ($a:ident $b:ident: $($vector:expr, |$x:ident, $y:ident| $scalar:expr;)*) => {$(
        let (found, first, second) = ($vector.to_array(), $a.to_array(), $b.to_array());
        for lane in 0..found.len() {
            let ($x, $y) = (first[lane], second[lane]);
            assert!(found[lane] == $scalar);
        }
    )*};
}

macro_rules! masks {
    ($a:ident $b:ident: $($mask:expr, |$x:ident, $y:ident| $scalar:expr;)*) => {$(
        let (found, first, second) = ($mask, $a.to_array(), $b.to_array());
        let mut bits = 0u64;
        for lane in 0..first.len() {
            let ($x, $y) = (first[lane], second[lane]);
            bits |= ($scalar as u64) << lane;
        }
        assert!(found.to_bitmask() == bits);
    )*};
}

macro_rules! reductions {
    ($a:ident: $($method:ident, |$x:ident, $y:ident| $scalar:expr;)*) => {$(
        let all = $a.to_array();
        let mut $x = all[0];
        for lane in 1..all.len() {
            let $y = all[lane];
            $x = $scalar;
        }
        assert!($a.$method() == $x);
    )*};
}

macro_rules! checks {
    ($($name:ident: $T:ident $M:ident $N:literal;)*) => {$(
        mod $name {
            use crate::Random;
            use std::simd::prelude::*;

            type Vector = Simd<$T, $N>;

            pub fn check(random: &mut Random) {
                let (a, b) = (vector(random), vector(random));
                arithmetic(a, b);
                bits(a, b);
                comparisons(a, b);
                reductions(a);
                casts(a, b);
                mask(a, b, random.next());
                mask(a, b, 0);
                mask(a, b, !0);
                slices(a, b);
            }

            pub fn vector(random: &mut Random) -> Vector {
                let mut lanes = [0; $N];
                for lane in 0..$N {
                    lanes[lane] = random.lane($T::BITS) as $T;
                }
                Simd::from_array(lanes)
            }

            fn arithmetic(a: Vector, b: Vector) {
                let mut c = a;
                c += b;
                c *= a;
                c -= b;
                lanes! { a b:
                    a + b, |x, y| x.wrapping_add(y);
                    a - b, |x, y| x.wrapping_sub(y);
                    a * b, |x, y| x.wrapping_mul(y);
                    c, |x, y| x.wrapping_add(y).wrapping_mul(x).wrapping_sub(y);
                    a.saturating_add(b), |x, y| x.saturating_add(y);
                    a.saturating_sub(b), |x, y| x.saturating_sub(y);
                    a.simd_min(b), |x, y| x.min(y);
                    a.simd_max(b), |x, y| x.max(y);
                    a.simd_clamp(b.simd_min(!b), b.simd_max(!b)), |x, y| x.clamp(y.min(!y), y.max(!y));
                }
            }

            fn bits(a: Vector, b: Vector) {
                let mut c = a;
                c <<= 3;
                c ^= b;
                c >>= 1;
                c &= a;
                c |= Simd::splat(4);
                lanes! { a b:
                    a & b, |x, y| x & y;
                    a | b, |x, y| x | y;
                    a ^ !b, |x, y| x ^ !y;
                    a << b, |x, y| x.wrapping_shl(y as u32);
                    a >> b, |x, y| x.wrapping_shr(y as u32);
                    c, |x, y| (x << 3 ^ y) >> 1 & x | 4;
                }
            }

            fn comparisons(a: Vector, b: Vector) {
                masks! { a b:
                    a.simd_eq(b), |x, y| x == y;
                    Simd::splat(1).simd_eq(b), |_x, y| y == 1;
                    a.simd_ne(b), |x, y| x != y;
                    a.simd_lt(b), |x, y| x < y;
                    a.simd_le(b), |x, y| x <= y;
                    a.simd_gt(b), |x, y| x > y;
                    a.simd_ge(b), |x, y| x >= y;
                    a.simd_le(b) & a.simd_gt(!b), |x, y| x <= y && x > !y;
                    a.simd_le(b) | a.simd_gt(!b), |x, y| x <= y || x > !y;
                    a.simd_le(b) ^ !a.simd_gt(!b), |x, y| (x <= y) == (x > !y);
                }
                assert!(a == a && (a == b) == (a.to_array() == b.to_array()));
            }

            fn reductions(a: Vector) {
                reductions! { a:
                    reduce_sum, |x, y| x.wrapping_add(y);
                    reduce_product, |x, y| x.wrapping_mul(y);
                    reduce_min, |x, y| x.min(y);
                    reduce_max, |x, y| x.max(y);
                    reduce_and, |x, y| x & y;
                    reduce_or, |x, y| x | y;
                    reduce_xor, |x, y| x ^ y;
                }
            }

            fn casts(a: Vector, b: Vector) {
                lanes! { a b:
                    a.cast::<u8>(), |x, _y| x as u8;
                    a.cast::<u16>(), |x, _y| x as u16;
                    a.cast::<u32>(), |x, _y| x as u32;
                    a.cast::<u64>(), |x, _y| x as u64;
                    a.cast::<i8>(), |x, _y| x as i8;
                    a.cast::<i16>(), |x, _y| x as i16;
                    a.cast::<i32>(), |x, _y| x as i32;
                    a.cast::<i64>(), |x, _y| x as i64;
                }
            }

            fn mask(a: Vector, b: Vector, bits: u64) {
                let mask = Mask::<$M, $N>::from_bitmask(bits);
                let every = !0u64 >> (64 - $N);
                let bits = bits & every;
                assert!(mask.to_bitmask() == bits);
                assert!(mask.any() == (bits != 0) && mask.all() == (bits == every));
                assert!(mask.first_set().unwrap_or(64) == bits.trailing_zeros() as usize);

                assert!(Mask::<$M, $N>::splat(true).all() && !Mask::<$M, $N>::default().any());
                assert!(Mask::<i8, $N>::from_bitmask(bits).select(a, b) == mask.select(a, b));
                assert!(Mask::<i64, $N>::from_bitmask(bits).select(a, b) == mask.select(a, b));

                let chosen = mask.select(a, b).to_array();
                for lane in 0..$N {
                    let is_set = bits >> lane & 1 == 1;
                    assert!(mask.test(lane) == is_set);
                    assert!(mask.to_simd()[lane] == -(is_set as $M));
                    assert!(chosen[lane] == if is_set { a.to_array()[lane] } else { b.to_array()[lane] });
                }
            }

            /// These aren't aligned as a vector is.
            fn slices(a: Vector, b: Vector) {
                let mut buffer = [7; 2 * $N + 2];
                b.copy_to_slice(&mut buffer[$N + 1..]);
                a.copy_to_slice(&mut buffer[1..]);
                assert!(buffer[0] == 7 && buffer[2 * $N + 1] == 7);
                assert!(buffer[1] == a.to_array()[0] && buffer[2 * $N] == b.to_array()[$N - 1]);
                assert!(Vector::from_slice(&buffer[1..]) == a && Vector::from_slice(&buffer[$N + 1..]) == b);
            }
        }
    )*};
}

checks! {
    bytes: u8 i8 16;
    most_bytes: u8 i8 64;
    signed_bytes: i8 i8 32;
    halves: u16 i16 16;
    signed_halves: i16 i16 8;
    words: u32 i32 4;
    signed_words: i32 i32 8;
    one_word: i32 i32 1;
    longs: u64 i64 4;
    signed_longs: i64 i64 2;
}

macro_rules! signs {
    ($random:ident: $($name:ident)*) => {$(
        let a = $name::vector($random);
        lanes! { a a:
            -a, |x, _y| x.wrapping_neg();
            a.abs(), |x, _y| x.wrapping_abs();
            a.saturating_neg(), |x, _y| x.saturating_neg();
        }
        masks! { a a:
            a.is_positive(), |x, _y| x > 0;
            a.is_negative(), |x, _y| x < 0;
        }
    )*};
}

fn signs(random: &mut Random) {
    signs!(random: signed_bytes signed_halves signed_words signed_longs);
}

macro_rules! differences {
    ($random:ident: $($name:ident)*) => {$(
        let (a, b) = ($name::vector($random), $name::vector($random));
        lanes! { a b:
            a.wrapping_neg(), |x, _y| x.wrapping_neg();
            a.abs_diff(b), |x, y| x.abs_diff(y);
        }
    )*};
}

fn differences(random: &mut Random) {
    differences!(random: bytes halves words longs);
}

fn swizzles(random: &mut Random) {
    let (table, indices) = (bytes::vector(random), bytes::vector(random) & Simd::splat(0x9f));
    let entries = table.to_array();
    lanes! { indices indices:
        table.swizzle_dyn(indices), |x, _y| if x < 16 { entries[x as usize] } else { 0 };
    }
}

fn main() {
    let random = &mut Random(1);
    for _ in 0..ROUNDS {
        bytes::check(random);
        most_bytes::check(random);
        signed_bytes::check(random);
        halves::check(random);
        signed_halves::check(random);
        words::check(random);
        signed_words::check(random);
        one_word::check(random);
        longs::check(random);
        signed_longs::check(random);
        signs(random);
        differences(random);
        swizzles(random);
    }
    assert!(format!("{:?} {:?}", u8x2::splat(3), mask8x2::from_bitmask(2)) == "[3, 3] [false, true]");
}
