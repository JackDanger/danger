// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mix(sum: u64, value: u128) -> u64 {
    sum.wrapping_mul(31).wrapping_add(value as u64).wrapping_add((value >> 64) as u64)
}

macro_rules! edges {
    ($($number:ident)*) => {$(
        let mut sum = 0;
        // Around each power of two and of ten, and around the squares of those.
        for base in [2, 10] {
            let mut power: Option<$number> = Some(1);
            while let Some(value) = power {
                let square = value.checked_mul(value).unwrap_or($number::MAX);
                let above = value.checked_mul(value + 1).unwrap_or($number::MAX);
                for near in [value - 1, value, value + 1, square - 1, square, above - 1, above] {
                    sum = mix(sum, near.isqrt() as u128);
                    sum = mix(sum, near.checked_ilog10().unwrap_or(99) as u128);
                    sum = mix(sum, near.checked_ilog(3).unwrap_or(99) as u128);
                    sum = mix(sum, near.checked_ilog(value).unwrap_or(99) as u128);
                }
                power = value.checked_mul(base);
            }
        }
        let most = $number::MAX;
        println!("{} {} {} {} {sum}", stringify!($number), most.isqrt(), most.ilog10(), most.ilog(most));
    )*};
}

fn main() {
    let mut sum = 0;
    for n in 0..=u16::MAX {
        sum = mix(mix(sum, n.isqrt() as u128), n.checked_ilog10().unwrap_or(99) as u128);
    }
    println!("{sum}");

    edges!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

    // Squares of numbers of every length, and their neighbors.
    let (mut random, mut wrong) = (0x9e37_79b9_7f4a_7c15u64, 0);
    for round in 0..2000 {
        random ^= random << 13;
        random ^= random >> 7;
        random ^= random << 17;
        let root = (random >> (round % 64)).max(1) as u128;
        let is_right = (root * root).isqrt() == root
            && (root * root - 1).isqrt() == root - 1
            && (root * root + 2 * root).isqrt() == root;
        wrong += !is_right as u32;
    }
    println!("{wrong}");

    const ROOT: u64 = u64::MAX.isqrt();
    const DIGITS: u32 = u128::MAX.ilog10();
    println!("{ROOT} {DIGITS} {:?} {:?}", (-1i32).checked_isqrt(), 0u8.checked_ilog10());
}
