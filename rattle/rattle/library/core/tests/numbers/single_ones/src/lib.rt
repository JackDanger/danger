// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function needs a clause about a number's lowest or highest one.

#![total]
#![never_panics]

pub fn zero_has_none() -> bool
    ensures { result ≡ true }
{
    0u8.highest_one().is_none() && 0i8.highest_one().is_none() && 0u8.bit_width() == 0
}

pub fn lowest(n: u64) -> u32
    requires { 0 < n }
    ensures { (n % 2 ^ result ≡ 0) × (n / 2 ^ result % 2 ≡ 1) }
{
    n.lowest_one().unwrap()
}

pub fn highest(n: usize) -> u32
    requires { 0 < n }
    ensures { 2 ^ result ≤ n × n < 2 ^ result * 2 }
{
    n.highest_one().unwrap()
}

pub fn lowest_of_a_negative() -> u32
    ensures { (212 % 2 ^ result ≡ 0) × (212 / 2 ^ result % 2 ≡ 1) }
{
    (-44i8).lowest_one().unwrap()
}

pub fn highest_of_a_negative() -> u32
    ensures { 2 ^ result ≤ 212 × 212 < 2 ^ result * 2 }
{
    (-44i8).highest_one().unwrap()
}

pub fn width() -> u32
    ensures { result ≡ 6 }
{
    44u32.bit_width()
}
