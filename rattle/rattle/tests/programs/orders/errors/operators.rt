// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! On 128 bits, the dialect checks these by calling `Add` and `Shl<u64>`. No import may replace them.

#![dialect(Rust)]

use core::ops::{Add, Shl};

pub impl Add for u128 as Odd {
    type Output = u128;

    fn add(self, _other: u128) -> u128 {
        0
    }
}

pub impl Shl<u64> for u128 as Odd {
    type Output = [u64; 64];

    fn shl(self, _amount: u64) -> [u64; 64] {
        [0; 64]
    }
}

mod imported {
    use super::Odd;

    fn increment(number: &mut u128) {
        *number += 1;
    }

    fn double(number: u128) -> u128 {
        number << 1u32
    }
}
