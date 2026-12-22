// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const LINE: usize = 100usize.next_power_of_two();
const SHIFT: u32 = LINE.ilog2();
const BILLION: u128 = 10u128.pow(9);

macro_rules! show_each {
    ($($T:ident)*) => {$(
        for a in [$T::MIN, 100, $T::MAX] {
            println!("{a}: {} {} {}", a.count_zeros(), a.leading_ones(), a.trailing_ones());
            println!("  {:x} {:x} {:x}", a.reverse_bits(), a.to_be(), a.rotate_right(131));
            println!("  {:?} {} {}", a.checked_shl($T::BITS), a.wrapping_shr(130), a.unbounded_shr(130));
            println!("  {:?} {} {:?}", a.overflowing_pow(3), a.saturating_pow(9), a.checked_ilog10());
            println!("  {:?} {} {:?}", a.overflowing_div(!0), a.saturating_div(!0), a.checked_rem_euclid(7));
            println!("  {} {} {}", a.midpoint(1), a.max(0).isqrt(), $T::from_be_bytes(a.to_ne_bytes()));
        }
    )*};
}

fn main() {
    println!("{LINE} {SHIFT} {BILLION} {} {}", std::i16::MIN, u16::max_value());
    show_each!(u8 i8 usize i64 u128 i128);

    println!("{:?} {} {}", 1usize.checked_add_signed(-2), 250u8.saturating_add_signed(9), 1u8.wrapping_sub_signed(-3));
    println!("{:?} {}", (-100i8).overflowing_add_unsigned(200), 0i8.saturating_sub_unsigned(200));
    println!("{:?} {:?}", u64::MAX.carrying_mul(u64::MAX, 7), u8::MAX.carrying_add(0, true));
    println!("{:?} {:?}", "-170141183460469231731687303715884105728".parse::<i128>(), "-1".parse::<u128>());
    println!("{} {}", (-2i8).strict_pow(7), i8::MIN.saturating_abs());

    println!("{}", u32::MAX.strict_add(1));
}
