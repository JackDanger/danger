// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An element's invariant may be broken between two writes.

#[derive(Clone, Copy)]
pub struct Range {
    low: u8,
    high: u8,
    ghost ordered: { low ≤ high },
}

pub fn move_up(all: &mut [Range], index: usize)
    requires { index < length all.old }
{
    all[index].low = 5;
    all[index].high = all[index].low + 2;
}

/// The indices may be equal.
pub fn move_both(all: &mut [Range; 4], one: usize, other: usize)
    requires one { one < 4 }
    requires other { other < 4 }
{
    all[one].low = 1;
    all[other].low = 2;
    all[one].high = 1;
    all[other].high = 2;
}

pub fn in_a_grid(mut grid: [[(Range, u8); 2]; 2], is_wide: bool) -> [[(Range, u8); 2]; 2] {
    grid[0][1].0.low = 5;
    grid[0][1].1 = 0;
    grid[0][1].0.high = if is_wide { 9 } else { 5 };
    grid
}

fn store(place: &mut u8, value: u8)
    ensures { place.new ≡ value }
{
    *place = value;
}

/// The invariant is broken, and a field is lent, at the loop's head.
#[partial]
pub fn by_borrows(all: &mut [Range], mut waits: bool)
    requires { 0 < length all.old }
{
    let low = &mut all[0].low;
    store(&mut all[0].high, 7);
    while waits {
        waits = false;
    }
    *low = 5;
}

/// Each statement has to keep one that is behind a reference.
pub fn shrink(all: [&mut Range; 2]) {
    all[0].low = all[0].high;
}
