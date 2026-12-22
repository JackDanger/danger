// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same as `long_array`, for the set whose keys have laws.

use std::collections::BTreeSet;
use std::hint::black_box;

fn main() -> u8 {
    let set = BTreeSet::from(black_box([7u64; 128 * 1024]));
    (set.len() != 1) as u8
}
