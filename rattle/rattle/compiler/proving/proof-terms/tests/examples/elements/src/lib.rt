// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Indexing arrays and slices.

fn third(all: &[u8; 4]) -> u8 {
    all[2]
}

fn pick(all: &[u8], index: usize) -> &u8
    requires { index < length all.now }
{
    &all[index]
}

fn put(all: &mut [u8; 4], value: u8)
    ensures { all.new ≡ specs.set all.old 1 value }
{
    all[1] = value;
}

fn put_in_slice(all: &mut [u8], index: usize, value: u8)
    requires { index < length all.old }
    ensures { all.new ≡ specs.set all.old index value }
{
    all[index] = value;
}

fn in_a_grid(grid: &mut [[(u8, u8); 2]; 2]) -> &mut u8 {
    &mut grid[0][1].0
}

/// An array's type varies with its elements' lifetimes.
fn of_references(left: &u8, right: &u8) {
    let both = [left, right];
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

fn peek(cursor: &Cursor<'_>) -> u8
    requires { cursor.now.at < length cursor.now.bytes.now }
{
    cursor.bytes[cursor.at]
}

fn peek_mut(cursor: &mut Cursor<'_>) -> u8
    requires { cursor.old.at < length cursor.old.bytes.now }
{
    cursor.bytes[cursor.at]
}

/// Both tests and the binding share one goal, and one name for the element.
fn inner_or_zero(all: &[Option<Option<u8>>], index: usize) -> u8
    requires { index < length all.now }
{
    match all[index] {
        Some(Some(value)) => value,
        _ => 0,
    }
}

fn clear_corner(grid: &mut [[Option<u8>; 2]; 2]) {
    if let Some(ref mut value) = grid[1][1] {
        *value = 0;
    }
}
