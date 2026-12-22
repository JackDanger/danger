// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators, methods and printing of 128-bit integers.

#![dialect(Rust)]

fn main() {
    let large = u128::from(u64::MAX) * 0xffff_ffff_ffff_fffd + 7;
    let small = i128::MIN + 12345;

    println!("{} {} {}", large / 1_000_003, large % 1_000_003, large - (1 << 100));
    println!("{} {} {} {}", small / -7, small % 7, -small, small >> 100);
    println!("{large:#x} {large:o} {small:X} {:b} {:>42?}", -2i128, u128::MAX);

    println!("{} {}", large.checked_mul(2).is_none(), i128::MIN.checked_neg().is_none());
    println!("{} {} {}", large.count_ones(), (large >> 70).leading_zeros(), large.reverse_bits());
    println!("{} {} {}", u64::try_from(large).is_err(), large as i128, 1e30f64 as u128);
}
