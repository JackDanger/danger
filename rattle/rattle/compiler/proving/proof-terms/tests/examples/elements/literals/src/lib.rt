// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Array literals, and words that need 64 bits.

fn three(first: u8) -> [u8; 3]
    ensures { result ≡ specs.three first }
{
    [first, 2, 3]
}

fn large() -> usize
    ensures { result ≡ 2 ^ 40 }
{
    1099511627776
}

fn is_below_zero() -> bool
    ensures { result ≡ true }
{
    let n: isize = -5;
    n < 0
}
