// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code fills a slice with equal values, whatever their `clone` does.

use core::slice::fill_copies;

ghost { from native.List use replicate };

#[derive(PartialEq)]
struct Mark(u16, u8);

impl Copy for Mark {}

impl Clone for Mark {
    fn clone(&self) -> Mark {
        Mark(0, 0)
    }
}

#[total]
fn blank<T: Copy>(cells: &mut [T], value: T)
    ensures { cells.new ≡ replicate (length cells.old) value }
{
    fill_copies(cells, value);
}

fn fills<const N: usize>() -> bool {
    let mut cells = [Mark(1, 1); N];
    blank(&mut cells, Mark(7, 9));
    cells.iter().all(|cell| *cell == Mark(7, 9))
}

fn main() -> u8 {
    if fills::<0>() && fills::<7>() && fills::<9>() && fills::<100>() && fills::<5000>() { 0 } else { 1 }
}
