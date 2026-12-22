// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its status follows only from what `split_off` promises.

use std::collections::BTreeMap;

/// The entry at the key itself moves.
fn split() -> u8
    ensures { result ≡ 21 }
{
    let mut lower: BTreeMap<u32, u8> = BTreeMap::new();
    lower.insert(1, 0);
    lower.insert(2, 0);
    lower.insert(3, 0);
    let upper = lower.split_off(&2);
    let (kept, moved) = (lower.len(), upper.len());
    if kept == 1 && moved == 2 { 21 } else { 0 }
}

fn main() -> u8
    ensures { result ≡ 21 }
{
    split()
}
