// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's operators give what the plain ones do, and say that their checks passed.

#![dialect(Rust)]

pub struct State {
    pub bits: u64,
}

pub fn low(a: u8) -> u8
    ensures { result ≡ a % 8 }
{
    a % 8
}

pub fn unsigned(a: usize, b: usize) -> usize
    ensures { result ≡ (a * b + 1 - a) / b }
{
    (a * b + 1 - a) / b
}

pub fn signed(a: isize, b: isize) -> isize
    ensures { result ≡ specs.quotient (specs.negated a *ℤ b +ℤ a -ℤ b) (specs.remainder a b) }
{
    (-a * b + a - b) / (a % b)
}

pub fn shifts(a: u16, b: i8) -> (u16, i8)
    ensures { result ≡ (a * 8 % 2 ^ 16 / 2, specs.shifted_right b 2) }
{
    (a << 3 >> 1, b >> 2)
}

pub fn widened(a: u8, b: i32, c: char) -> (usize, i16, isize, u64)
    ensures { result ≡ (a / 2 ^ a, pos a, b, c) }
{
    (a as usize >> a, a as i16, b as isize, c as u64)
}

pub fn assigned(mut a: u64, state: &mut State)
    ensures { state.new.bits ≡ state.old.bits + a * a }
{
    a *= a;
    state.bits += a;
}

pub fn ordered(a: u32, b: u32) -> u32
    ensures { b ≤ a }
{
    a - b
}

pub fn fitting(a: i8, b: i8) -> i8
    ensures { specs.Fits 8 (a +ℤ b) }
{
    a + b
}

#[never_panics]
pub fn small(a: u8) -> u8 {
    a % 8 * 2 + 1
}

macro_rules! four_times {
    ($statement:expr) => {{
        $statement;
        $statement;
        $statement;
        $statement;
    }};
}

/// Written out, its result would have 2 ^ 64 terms.
pub fn scramble(state: &mut State) {
    four_times!(four_times!(four_times!(state.bits ^= state.bits >> 7)))
}
