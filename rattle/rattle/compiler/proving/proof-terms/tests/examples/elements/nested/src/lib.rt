// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Elements that are arrays or slices themselves.

fn corner(cube: &[[[u8; 2]; 2]; 2]) -> u8 {
    cube[1][1][1]
}

fn corner_mut(cube: &mut [[[u8; 2]; 2]; 2]) -> &mut u8 {
    &mut cube[1][1][1]
}

fn written_and_read(value: u8) -> u8
    ensures { result ≡ value }
{
    let mut cell = [[[[0; 1]; 1]; 1]; 1];
    cell[0][0][0][0] = value;
    cell[0][0][0][0]
}

fn first_row<'a>(rows: &[&'a [u8]; 2]) -> &'a [u8] {
    &rows[0][..]
}

fn first_row_mut<'r>(rows: &'r mut [&mut [u8]; 2]) -> &'r mut [u8] {
    rows[0]
}

fn clear_corner(rows: &mut [&mut [u8]]) {
    if 0 < rows.len() && 0 < rows[0].len() {
        rows[0][0] = 0;
    }
}

/// The row is copied, so the result outlives the loan of `rows`.
fn first_byte<'a>(rows: &mut [&'a [u8]; 2]) -> Option<&'a u8> {
    if 0 < rows[0].len() {
        Some(&rows[0][0])
    } else {
        None
    }
}

fn behind_a_reference(bytes: &&mut [u8]) -> u8 {
    if 0 < bytes.len() {
        bytes[0]
    } else {
        0
    }
}
