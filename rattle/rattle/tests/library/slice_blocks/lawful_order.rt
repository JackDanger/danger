// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lawful `cmp` and `partial_cmp`, on runs of every length around a block's.

use std::cmp::Ordering;
use std::sync::atomic::{self, AtomicU32};

/// Raises each element in turn, and lowers the next, and counts the wrong answers.
fn wrong_answers<T: Ord + Copy>(low: T, middle: T, high: T) -> u32 {
    let (whole, mut changed) = ([middle; 302], [middle; 302]);
    let mut wrong = 0;
    for len in 0..300 {
        let left = &whole[1..len + 1];
        wrong += Ord::cmp(&left, &&changed[..len]).is_ne() as u32 + !(left < &changed[..len + 1]) as u32;
        for at in 0..len {
            changed[at] = high;
            changed[at + 1] = low;
            let right = &changed[..len];
            wrong += Ord::cmp(&left, &right).is_ge() as u32 + !(right > left) as u32;
            changed[at] = middle;
            changed[at + 1] = middle;
        }
    }
    wrong
}

static CALLS: AtomicU32 = AtomicU32::new(0);

/// It is as large as a scalar, and it counts its comparisons.
#[derive(Clone, Copy)]
struct Byte(u8);

impl PartialEq for Byte {
    fn eq(&self, other: &Self) -> bool {
        CALLS.fetch_add(1000, atomic::Ordering::Relaxed);
        self.0 == other.0
    }
}

impl Eq for Byte {}

impl PartialOrd for Byte {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(Ord::cmp(self, other))
    }
}

impl Ord for Byte {
    fn cmp(&self, other: &Self) -> Ordering {
        CALLS.fetch_add(1, atomic::Ordering::Relaxed);
        Ord::cmp(&self.0, &other.0)
    }
}

fn main() {
    assert!(wrong_answers(0u8, 0x7f, 0x80) + wrong_answers(-1i16, 0, 1) == 0);
    assert!(wrong_answers('a', 'b', '\u{10000}') + wrong_answers(1u64, 1 << 32, 1 << 63) == 0);

    let left = [Byte(1); 200];
    let mut right = left;
    right[50] = Byte(2);
    assert!(left < right && CALLS.swap(0, atomic::Ordering::Relaxed) == 51);
    assert!(right.cmp(&left).is_gt() && CALLS.swap(0, atomic::Ordering::Relaxed) == 51);
}
