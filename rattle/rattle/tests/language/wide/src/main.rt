// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! 128-bit integers.

const WORD: u128 = 1 << 64;

#[derive(Clone, Copy)]
struct Sum {
    count: u8,
    total: u128,
}

fn add(a: u64, b: u64) -> u128
    ensures { result ≡ a + b }
{
    a as u128 + b as u128
}

fn distance(from: u64, to: u64) -> i128 {
    to as i128 - from as i128
}

fn sign(value: i128) -> u8 {
    match value {
        -0x8000_0000_0000_0000_0000_0000_0000_0000..=-1 => 1,
        0 => 0,
        1..=0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff => 2,
    }
}

fn main() -> u8 {
    let sum = Sum {
        count: 7,
        total: add(0xffff_ffff_ffff_ffff, 2),
    };
    if sum.total > WORD && sum.total >> 64 == 1 && sign(distance(3, 2)) == 1 {
        sum.count
    } else {
        0
    }
}
