// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::num::NonZero;

macro_rules! unsigned {
    ($($T:ident)*) => {$(
        for value in [1, 2, 7, 10, 99, $T::MAX / 2, $T::MAX / 2 + 1, $T::MAX / 2 + 2, $T::MAX] {
            let (a, b) = (NonZero::new(value).unwrap(), NonZero::<$T>::new(3).unwrap());
            print!("{a}: {} {:?} {:?} {}", a.count_ones(), a.checked_pow(0), a.checked_pow(2), a.saturating_pow(3));
            print!(" {:?} {} {} {}", a.checked_next_power_of_two(), a.ilog10(), a.isqrt(), a.midpoint(b));
            let (mut quotient, mut rest, mut union) = ($T::MAX, $T::MAX, a);
            quotient /= a;
            rest %= a;
            union |= b;
            union |= 64;
            println!(" {} {} {quotient} {rest} {union} {} {}", a.div_ceil(b), a.cast_signed(), a | 0, 16 | a);
        }
        println!("{}", NonZero::<$T>::BITS);
    )*};
}

macro_rules! signed {
    ($($T:ident)*) => {$(
        for value in [$T::MIN, $T::MIN + 1, -12, -1, 1, 5, $T::MAX] {
            let (a, b) = (NonZero::new(value).unwrap(), NonZero::<$T>::new(-3).unwrap());
            print!("{a}: {} {} {} {}", a.count_ones(), a.is_positive(), a.is_negative(), a.cast_unsigned());
            print!(" {} {:?} {} {}", a.saturating_mul(b), a.checked_pow(2), a.saturating_pow(3), a.unsigned_abs());
            print!(" {:?} {:?} {} {}", a.checked_abs(), a.overflowing_abs(), a.saturating_abs(), a.wrapping_abs());
            print!(" {:?} {:?} {} {}", a.checked_neg(), a.overflowing_neg(), a.saturating_neg(), a.wrapping_neg());
            println!(" {} {} {} {} {}", b.abs(), -b, -&b, a | 0, 16 | a);
        }
        println!("{}", NonZero::<$T>::BITS);
    )*};
}

fn main() {
    unsigned!(u8 u32 usize u128);
    signed!(i8 i16 i64 i128);
}
