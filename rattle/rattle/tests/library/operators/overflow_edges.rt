// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum or a difference overflows just when the exact result doesn't fit.

use std::hint::black_box;

macro_rules! edges {
    ($name:ident, $T:ty) => {
        #[inline(never)]
        fn $name(values: &[$T]) {
            let (mut wrong, mut sums, mut differences) = (0u32, 0u32, 0u32);
            for &a in values {
                for &b in values {
                    let (a, b) = (black_box(a), black_box(b));
                    let fits = |exact: i128| <$T>::MIN as i128 <= exact && exact <= <$T>::MAX as i128;
                    let (sum, difference) = (a as i128 + b as i128, a as i128 - b as i128);

                    wrong += (a.checked_add(b).is_some() != fits(sum)) as u32;
                    wrong += (b.checked_add(a).is_some() != fits(sum)) as u32;
                    wrong += (a.overflowing_add(b).1 == fits(sum)) as u32;
                    wrong += (a.checked_sub(b).is_some() != fits(difference)) as u32;
                    wrong += (a.overflowing_sub(b).1 == fits(difference)) as u32;
                    if fits(sum) {
                        wrong += ((a + b) as i128 != sum) as u32;
                        sums += 1;
                    }
                    if fits(difference) {
                        wrong += ((a - b) as i128 != difference) as u32;
                        differences += 1;
                    }
                }
            }
            println!("{} {wrong} {sums} {differences}", stringify!($T));
        }
    };
}

edges!(of_i8, i8);
edges!(of_i16, i16);
edges!(of_i32, i32);
edges!(of_i64, i64);
edges!(of_u8, u8);
edges!(of_u16, u16);
edges!(of_u32, u32);
edges!(of_u64, u64);

macro_rules! around {
    ($T:ty) => {
        [
            <$T>::MIN,
            <$T>::MIN + 1,
            <$T>::MIN / 2,
            0,
            1,
            2,
            <$T>::MAX / 2,
            <$T>::MAX / 2 + 1,
            <$T>::MAX - 1,
            <$T>::MAX,
            !0,
            !1,
        ]
    };
}

fn main() {
    of_i8(&around!(i8));
    of_i16(&around!(i16));
    of_i32(&around!(i32));
    of_i64(&around!(i64));
    of_u8(&around!(u8));
    of_u16(&around!(u16));
    of_u32(&around!(u32));
    of_u64(&around!(u64));
}
