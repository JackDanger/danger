// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for` needs no measure, since it ends by how many items it has left.

ghost { from Rattle.core.specs.Traits.Iterator.Ending use RunsOut };

// ---- Ranges of integers

#[total]
pub fn last_below(limit: usize) -> usize {
    let mut last = 0;
    for index in 0..limit {
        last = index;
    }
    last
}

#[total]
pub fn idle(low: i32, high: i32, wide: u128, word: isize) {
    for _ in low..high {
        for _ in 0..wide / 2 {}
    }
    for _ in -3..word {}
    for _ in 0..255u8 {}
}

// ---- Iterators

#[total]
pub fn last_nonzero(rows: &[&[u8]]) -> u8 {
    let mut found = 0;
    'rows: for row in rows {
        for &byte in *row {
            if byte == 0 {
                continue 'rows;
            }
            found = byte;
        }
    }
    found
}

#[total]
pub fn last_set(bytes: &[u8]) -> u8 {
    let mut found = 0;
    for &byte in bytes {
        if byte == 0 {
            continue;
        }
        found = byte;
    }
    found
}

#[total]
pub fn clear(bytes: &mut [u8]) {
    for byte in bytes {
        *byte = 0;
    }
}

#[total]
pub fn last_index<T>(items: &[T]) -> usize {
    let mut last = 0;
    for (index, _) in (0..items.len()).rev().zip(items) {
        last = index;
    }
    last
}

#[total]
pub fn skip_rest(rest: &mut core::ops::Range<u8>, last: u64) {
    for _ in rest {}
    for _ in 1..=last {}
}

pub fn last_item<I: Iterator<Item = u8> + Copy>(items: I) -> u8
    total_if { RunsOut I-Iterator.remaining (I-Iterator.next-total_if this-call) items }
{
    let mut last = 0;
    for item in items {
        last = item;
    }
    last
}

// ---- With an invariant

#[total]
pub fn count(limit: u32) -> u32
    ensures { result ≡ limit }
{
    let mut count = 0;
    for turn in 0..limit {
        count = turn + 1;
    }
    count
}

/// Its iterator never ends, so it is given a measure.
#[total]
pub fn spend(mut fuel: u8) {
    for cost in core::iter::repeat(1u8) {
        if fuel < cost || cost == 0 {
            break;
        }
        fuel -= cost;
    }
}
