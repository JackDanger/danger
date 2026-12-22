// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector of 32 bytes and a float keep their values while bytes are copied and filled.

#![dialect(Rust)]

use std::hint::black_box;
use std::ptr;
use std::simd::prelude::*;

fn main() {
    let mut bytes = [0u8; 260];
    let (mut lanes, mut product) = (u64x4::from_array(black_box([1, 2, 3, 4])), black_box(0.5));
    for turn in 1..4 {
        let first = bytes.as_mut_ptr();
        unsafe {
            ptr::copy(first.add(60), first, black_box(200));
            first.write_bytes(turn, black_box(200));
        }
        lanes += lanes * u64x4::splat(bytes[0] as u64);
        product += product * turn as f64;
    }
    assert_eq!(lanes.to_array(), [24, 48, 72, 96]);
    assert_eq!(product, 12.0);
}
