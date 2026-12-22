// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::num::{Saturating, Wrapping};

macro_rules! show {
    ($($T:ident)*) => {$(
        for value in [$T::MIN, $T::MAX, 0, 1, 6, $T::MAX / 3, $T::MIN / 3] {
            let a = Saturating(value);
            print!("{a}: {} {} {} {}", a.count_ones(), a.count_zeros(), a.leading_zeros(), a.trailing_zeros());
            print!(" {:x} {:x} {:x} {:x}", a.rotate_left(3), a.rotate_right(131), a.swap_bytes(), a.reverse_bits());
            print!(" {:x} {:x} {:x}", a.to_be(), Saturating::<$T>::from_be(a), Wrapping(value).reverse_bits());
            println!(" {} {} {} {}", a.to_le() == Saturating::<$T>::from_le(a), a.pow(0), a.pow(2), a.pow(3));
        }
        println!("{} {} {}", Saturating::<$T>::MIN, Saturating::<$T>::MAX, Saturating::<$T>::BITS);
    )*};
}

fn main() {
    show!(u8 i8 u16 i32 u64 isize u128 i128);

    for value in [i8::MIN, -3, 0, 5, i8::MAX] {
        let a = Saturating(value);
        println!("{} {} {} {} {} {}", -a, -&a, a.abs(), a.signum(), a.is_positive(), a.is_negative());
    }
    println!("{} {}", Saturating(64u32).is_power_of_two(), Saturating(0u32).is_power_of_two());

    let (a, b) = (Wrapping(200u8), Wrapping(100u8));
    println!("{} {} {} {} {}", a + &b, &a - b, &a * &b, &a / &b, a % &b);
    println!("{} {} {} {} {}", a & &b, &a | b, &a ^ &b, !&a, -&a);
    println!("{} {} {}", a << &9, &a >> 9, &a << &1);
    let mut c = a;
    c += &b;
    c *= &7;
    c ^= &b;
    c |= &1;
    c <<= &2;
    c -= 3;
    println!("{c}");

    let (d, e) = (Saturating(100i8), Saturating(-50i8));
    println!("{} {} {} {} {}", d + &d, &e - d, &d * &e, &d / &e, !&e);
    let mut f = d;
    f += &d;
    f -= &1;
    f &= &e;
    f *= 3;
    println!("{f}");

    let all = [Saturating(200u8), Saturating(100)];
    println!("{} {}", all.iter().sum::<Saturating<u8>>(), all.into_iter().product::<Saturating<u8>>());
}
