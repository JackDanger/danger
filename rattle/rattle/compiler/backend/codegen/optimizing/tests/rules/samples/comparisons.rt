// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::simd::Simd;

pub fn chosen_load(word: &u64, other: u64) -> u64 {
    let loaded = *word;
    if loaded > other { loaded } else { other }
}

pub fn squared_load(word: &u64) -> u64 {
    let loaded = *word;
    loaded.wrapping_mul(loaded)
}

pub fn above_number(x: u64) -> bool {
    x > 9
}

pub fn at_most(x: u64, y: u64, yes: u64, no: u64) -> u64 {
    if x <= y { yes } else { no }
}

pub fn swapped_difference(a: u64, b: u64, difference: &mut u64) -> bool {
    *difference = a.wrapping_sub(b);
    b < a
}

pub fn extended_byte(x: u8, call: fn() -> u64) -> u64 {
    if (x as u64) < 9 { call() } else { 3 }
}

pub fn three_ways(a: u64, b: u64, below: fn() -> u64, above: fn() -> u64) -> u64 {
    if a < b {
        below()
    } else if a > b {
        above()
    } else {
        0
    }
}

pub fn carry_of_sum(a: u64, b: u64, call: fn(u64, u64) -> u64) -> u64 {
    let sum = a.wrapping_add(b);
    if sum < a { call(a, sum) } else { call(sum, a) }
}

pub fn one_more(x: u64) -> u64 {
    x.wrapping_add(1)
}

pub fn zero() -> u64 {
    0
}

pub fn carried_choice(count: u64, call: fn() -> u64) -> u64 {
    let mut most = 0;
    for _ in 0..count {
        let next = call();
        most = if most > next { most } else { next };
    }
    most
}

pub fn lookup(table: &[u8; 16], places: &[u8; 16]) -> [u8; 16] {
    Simd::from_array(*table)
        .swizzle_dyn(Simd::from_array(*places))
        .to_array()
}
