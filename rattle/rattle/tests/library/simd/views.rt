// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector's lanes can be borrowed.

use std::simd::u16x4;

fn replaced(mut vector: u16x4, other: &u16x4) -> u16x4 {
    *vector.as_mut_array() = *other.as_array();
    vector
}

#[partial]
fn main() -> u8 {
    let mut vector = u16x4::from_array([1, 2, 3, 4]);
    vector[1] = 500;
    let sums = replaced(vector, &(vector + vector));
    if sums[0] == 2 && sums[1] == 1000 && sums[3] == 8 { 0 } else { 1 }
}
