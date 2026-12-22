// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists of buffers at offsets. The input holds `abcdef` and a newline, and the program writes the same
//! out of order.

use std::io::{self, IoSlice, IoSliceMut};

const CURSOR: usize = usize::MAX;

const DSYNC: u32 = 0x2;

const APPEND: u32 = 0x10;

#[unconfined]
fn main() -> u8 {
    let mut one = [0];
    let mut two = [0; 8];
    let Ok(3) = io::read_vectored_at(
        0,
        &mut [IoSliceMut::new(&mut one), IoSliceMut::new(&mut two)],
        4,
    ) else {
        return 1;
    };
    if one[0] != b'e' || two[0] != b'f' {
        return 2;
    }

    // That left the cursor at the start.
    let Ok(1) = io::read_vectored_with(0, &mut [IoSliceMut::new(&mut one)], CURSOR, 0) else {
        return 3;
    };
    let Ok(5) = io::read_vectored_with(0, &mut [IoSliceMut::new(&mut two)], 2, 0) else {
        return 4;
    };
    if one[0] != b'a' || two[0] != b'c' {
        return 5;
    }

    let Ok(3) = io::write_vectored_at(
        1,
        &[IoSlice::new(b"cd"), IoSlice::new(b""), IoSlice::new(b"e")],
        2,
    ) else {
        return 6;
    };
    let Ok(1) = io::write_vectored_with(1, &[IoSlice::new(b"a")], CURSOR, 0) else {
        return 7;
    };
    let Ok(1) = io::write_vectored_with(1, &[IoSlice::new(b"b")], CURSOR, DSYNC) else {
        return 8;
    };
    let Ok(2) = io::write_vectored_with(1, &[IoSlice::new(b"f\n")], 0, APPEND) else {
        return 9;
    };
    0
}
