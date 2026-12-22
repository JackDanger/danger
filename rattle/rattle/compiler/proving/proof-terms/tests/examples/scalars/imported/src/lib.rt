// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop's invariant uses modules of `proofs/` that cite no goal.

#[total]
pub fn double(count: u8) -> u16
    ensures { result ≡ 2 * count }
{
    let (mut left, mut sum) = (count, 0);
    while left > 0 {
        left -= 1;
        sum += 2;
    }
    sum
}
