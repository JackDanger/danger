// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists of buffers that are empty or too long. The input is this file.

use std::io::{self, IoSlice, IoSliceMut};

/// Each byte is a buffer of its own.
#[partial]
#[unconfined]
fn scatter(mut rest: &mut [u8]) -> usize {
    let mut list = Vec::new();
    while rest.len() > 0 {
        let (first, others) = rest.split_at_mut(1);
        list.push(IoSliceMut::new(first));
        rest = others;
    }
    match io::read_vectored(0, &mut list) {
        Ok(count) => count,
        Err(_) => 0,
    }
}

#[unconfined]
fn main() -> u8 {
    let nothing: [IoSlice<'_>; 0] = [];
    let Ok(0) = io::write_vectored(1, &nothing) else {
        return 1;
    };

    let mut no_room: [IoSliceMut<'_>; 0] = [];
    let Ok(0) = io::read_vectored(0, &mut no_room) else {
        return 2;
    };

    let Err(_) = io::write_vectored(99, &[IoSlice::new(b"x")]) else {
        return 3;
    };

    // Only the first 1024 buffers are used.
    let mut buffer = [0; 2000];
    if scatter(&mut buffer) != 1024 || buffer[1023] == 0 || buffer[1024] != 0 {
        return 4;
    }

    // A buffer can be used while its list is still in scope.
    let mut byte = [0];
    let mut list = [IoSliceMut::new(&mut byte)];
    let Ok(1) = io::read_vectored(0, &mut list) else {
        return 5;
    };
    if byte[0] == 0 { 6 } else { 0 }
}
