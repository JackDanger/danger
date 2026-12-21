// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub fn after_compare(count: u64, a: u64, b: u64) -> u64 {
    count.wrapping_add((a < b) as u64)
}

pub fn takes_carry(count: u64, a: u64, b: u64, c: u64) -> u64 {
    let once = count.wrapping_add((a < b) as u64);
    once.wrapping_add((b < c) as u64)
}

pub fn scaled_sum(base: u64, index: u64) -> u64 {
    base.wrapping_add(index << 3)
}

pub fn and_not(a: u64, b: u64) -> u64 {
    a & !b
}

pub fn clear_lowest(a: u64) -> u64 {
    a & a.wrapping_sub(1)
}

pub fn keep_lowest(a: u64) -> u64 {
    a & a.wrapping_neg()
}

pub fn test_mask(flags: &u32, call: fn() -> u64) -> u64 {
    if *flags & 0x30 != 0 { call() } else { 0 }
}

pub fn test_bit(set: u64, at: u32, call: fn() -> u64) -> u64 {
    if set.wrapping_shr(at) & 1 != 0 {
        call()
    } else {
        0
    }
}

pub fn order_of_keys(a: u128, b: u128) -> bool {
    a < b
}

pub fn magnitude(x: i64) -> i64 {
    x.wrapping_abs()
}

pub fn checked_sum(kept: i64, dying: i64, call: fn(i64) -> i64) -> i64 {
    (kept + dying) ^ call(kept)
}

pub fn update(word: &mut u64, by: u64) {
    *word ^= by;
}

pub fn newer_term(words: &mut [u64; 3], low: u64, a: u64, b: u64, more: u64) {
    let (sum, carry) = low.overflowing_add(a.wrapping_mul(b));
    let (high, carry) = words[1].carrying_add(more, carry);
    *words = [sum, high, words[2].wrapping_add(carry as u64)];
}
