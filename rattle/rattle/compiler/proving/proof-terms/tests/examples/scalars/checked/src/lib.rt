// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's operators have no goal, unless their function restricts its panics.

#![dialect(Rust)]

pub fn unsigned(mut a: u8, b: u8, word: usize) -> usize {
    a += a * b - a / b;
    a *= b;
    word << a % 3 >> 1
}

pub fn signed(a: i32, b: i32, word: &mut isize) -> i32 {
    *word = -5_000_000_000 / *word % -3;
    -(7 % b) / -1 >> a
}

pub fn floats(mut a: f64, b: f64) -> f64 {
    a /= b;
    a - 1.5
}

pub fn sum(a: usize, b: usize) -> usize
    panics_only_if { 2 ^ usize_bits ≤ a + b }
{
    a + b
}

pub fn ratio(a: i8, b: i8) -> i8
    panics_only_if { (b ≡ pos 0) ⊎ ¬ specs.Fits 8 (specs.quotient a b) }
{
    a / b
}

pub async fn later(a: u32, b: u32) -> u32
    panics_only_if { b ≡ 0 }
{
    a % b
}

#[never_panics]
pub fn distance(a: u16, b: u16) -> u16 {
    if a < b {
        return 0;
    }
    let gap = a - b;
    gap
}
