// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares each function with a loop over bytes, at every short length and around each boundary.

use super::*;

const ROOM: usize = 3 * LONG;

fn lengths() -> impl Iterator<Item = usize> {
    (0..300).chain(LONG - 70..LONG + 70)
}

fn pattern() -> Vec<u8> {
    (0..ROOM).map(|it| (it * 31 + it / 251) as u8).collect()
}

#[test]
fn copies() {
    let from = pattern();
    for len in lengths() {
        for (source, target) in [(0, 0), (1, 7), (15, 3), (33, 64)] {
            let (mut got, mut want) = (vec![0xaa; ROOM], vec![0xaa; ROOM]);
            unsafe { memcpy(got.as_mut_ptr().add(target), from.as_ptr().add(source), len) };
            (0..len).for_each(|it| want[target + it] = from[source + it]);
            assert!(got == want, "{len} {source} {target}");
        }
    }
}

#[test]
fn moves() {
    let before = pattern();
    for len in lengths() {
        for distance in (0..140).chain([len.saturating_sub(1), len, len + 1]) {
            for (source, target) in [(5, 5 + distance), (5 + distance, 5)] {
                let (mut got, mut want) = (before.clone(), before.clone());
                let start = got.as_mut_ptr();
                unsafe { memmove(start.add(target), start.add(source), len) };
                (0..len).for_each(|it| want[target + it] = before[source + it]);
                assert!(got == want, "{len} {source} {target}");
            }
        }
    }
}

#[test]
fn fills() {
    for len in lengths() {
        for (target, value) in [(0, 0), (3, 0x1ff), (17, -2)] {
            let (mut got, mut want) = (pattern(), pattern());
            unsafe { memset(got.as_mut_ptr().add(target), value, len) };
            (0..len).for_each(|it| want[target + it] = value as u8);
            assert!(got == want, "{len} {target}");
        }
    }
}

#[test]
fn comparisons() {
    let left = pattern();
    for len in 0..100 {
        // A later byte differs the other way, and one past the end doesn't count.
        for at in 0..=len {
            for (first, later) in [(1, 255), (255, 1), (128, 128)] {
                let mut right = left.clone();
                right[9 + at] = right[9 + at].wrapping_add(first);
                right[10 + at] = right[10 + at].wrapping_add(later);
                let (a, b) = (&left[9..9 + len], &right[9..9 + len]);
                let order = unsafe { memcmp(a.as_ptr(), b.as_ptr(), len) };
                assert_eq!(order.cmp(&0), a.iter().cmp(b.iter()), "{len} {at}");
                let differ = unsafe { bcmp(a.as_ptr(), b.as_ptr(), len) };
                assert_eq!(differ != 0, order != 0, "{len} {at}");
            }
        }
    }
}
