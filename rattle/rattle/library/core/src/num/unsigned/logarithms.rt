// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Logarithms to base 10, which round down. The number of bits leaves two possible answers.

const POWERS_OF_TEN: &[u64; 20] = &[
    1, 10, 100, 1_000,
    10_000, 100_000, 1_000_000, 10_000_000,
    100_000_000, 1_000_000_000, 10_000_000_000, 100_000_000_000,
    1_000_000_000_000, 10_000_000_000_000, 100_000_000_000_000, 1_000_000_000_000_000,
    10_000_000_000_000_000, 100_000_000_000_000_000, 1_000_000_000_000_000_000, 10_000_000_000_000_000_000,
];

#[inline]
pub(crate) const fn ten_to(exponent: u32) -> u64
    requires { exponent < 20 }
    ensures { result ≡ 10 ^ exponent }
{
    POWERS_OF_TEN[exponent as usize]
}

/// The greater of the two answers for a number whose highest bit is at `place`. 1233 / 4096 is just below log₁₀ 2.
#[inline]
const fn at_most(place: u32) -> u32
    requires { place < 128 }
    ensures close { (10 ^ result ≤ 2 ^ place * 10) × (2 ^ place * 2 ≤ 10 ^ result * 10) }
    ensures small { (place < 64 → result < 20) × result < 39 }
{
    (place + 1) * 1233 / 4096
}

#[inline]
const fn of_u64(n: u64) -> u32
    requires { 0 < n }
    ensures { (10 ^ result ≤ n) × (n < 10 ^ result * 10) }
{
    let exponent = at_most(n.highest_place());
    exponent - (n < ten_to(exponent)) as u32
}

#[inline]
const fn of_u128(n: u128) -> u32
    requires { 0 < n }
    ensures { (10 ^ result ≤ n) × (n < 10 ^ result * 10) }
{
    let exponent = at_most(n.highest_place());
    let half = exponent / 2;
    let power = ten_to(half) as u128 * ten_to(exponent - half) as u128;
    exponent - (n < power) as u32
}

macro_rules! logarithms {
    ($from:ident, $Wide:ident: $($T:ident)*) => {$(
        impl $T {
            #[inline]
            pub(super) const fn decimal_place(self) -> u32
                requires { 0 < self }
                ensures { (10 ^ result ≤ self) × (self < 10 ^ result * 10) }
            {
                $from(self as $Wide)
            }
        }
    )*};
}

logarithms!(of_u64, u64: u8 u16 u32 u64 usize);
logarithms!(of_u128, u128: u128);
