// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lawful `==`, `starts_with`, `ends_with` and `contains`, on runs of every length around a block's.

use std::sync::atomic::{AtomicU32, Ordering};

/// Changes each element in turn, and counts the wrong answers.
fn wrong_answers<T: PartialEq + Copy>(common: T, other: T) -> u32 {
    let (whole, mut changed) = ([common; 301], [common; 301]);
    let mut wrong = 0;
    for len in 0..300 {
        let left = &whole[1..len + 1];
        wrong += !(left == &changed[..len]) as u32 + left.contains(&other) as u32;
        for at in 0..len {
            changed[at] = other;
            let right = &changed[..len];
            wrong += (left == right) as u32 + !right.contains(&other) as u32;
            wrong += whole.starts_with(right) as u32 + !right.ends_with(&left[at + 1..]) as u32;
            changed[at] = common;
        }
    }
    wrong
}

static CALLS: AtomicU32 = AtomicU32::new(0);

/// It is as large as a scalar, and its `eq` counts its calls.
#[derive(Clone, Copy)]
struct Counted<T>(T);

impl<T: PartialEq> PartialEq for Counted<T> {
    fn eq(&self, other: &Self) -> bool {
        CALLS.fetch_add(1, Ordering::Relaxed);
        T::eq(&self.0, &other.0)
    }
}

#[derive(Clone, Copy)]
struct Byte(u8);

impl PartialEq for Byte {
    fn eq(&self, other: &Self) -> bool {
        CALLS.fetch_add(1, Ordering::Relaxed);
        self.0 == other.0
    }
}

fn count_calls<T: PartialEq + Copy>(common: T, other: T) {
    let left = [common; 200];
    let mut right = left;
    right[20] = other;
    assert!(left != right && CALLS.swap(0, Ordering::Relaxed) == 21);
    assert!(right.contains(&other) && CALLS.swap(0, Ordering::Relaxed) == 21);
    assert!(!left.starts_with(&right[..150]) && CALLS.swap(0, Ordering::Relaxed) == 21);
}

fn main() {
    assert!(wrong_answers(0u8, 0x80) + wrong_answers(false, true) == 0);
    assert!(wrong_answers(1i16, 0x101) + wrong_answers('a', '\u{10061}') == 0);
    assert!(wrong_answers(7u64, 7 | 1 << 32) + wrong_answers(1.5f32, -1.5) == 0);
    assert!(wrong_answers(0.5f64, 0.25) + wrong_answers(Some(1u8), None) == 0);
    count_calls(Byte(1), Byte(2));
    count_calls(Counted(1u8), Counted(2));
    count_calls(Counted(1u16), Counted(2));
    count_calls(Counted(1u32), Counted(2));
    count_calls(Counted(1u64), Counted(2));
    count_calls(&Counted(1u8), &Counted(2));
}
