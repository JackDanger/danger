// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::mem::swap;

fn bytes<const N: usize>() {
    // The swapped arrays start at an odd address, and have neighbors that stay as they are.
    let mut all = vec![0u8; 2 * N + 3];
    for (index, byte) in all.iter_mut().enumerate() {
        *byte = (index * 7 + index / 251) as u8;
    }
    let before = all.clone();

    let (front, back) = all.split_at_mut(N + 1);
    let one: &mut [u8; N] = (&mut front[1..]).try_into().unwrap();
    let other: &mut [u8; N] = (&mut back[1..N + 1]).try_into().unwrap();
    swap(one, other);

    let is_swapped = all[1..N + 1] == before[N + 2..2 * N + 2] && all[N + 2..2 * N + 2] == before[1..N + 1];
    let is_kept = [0, N + 1, 2 * N + 2].iter().all(|at| all[*at] == before[*at]);
    print!("{N}:{} ", is_swapped && is_kept);
}

macro_rules! sizes {
    ($($size:literal)*) => {$( bytes::<$size>(); )*};
}

/// It has padding, pointers and a tag.
struct Record {
    flag: bool,
    names: [String; 7],
    next: Option<Box<Record>>,
    small: u16,
}

fn record(name: &str, next: Option<Box<Record>>) -> Record {
    Record { flag: next.is_some(), names: std::array::from_fn(|n| format!("{name}{n}")), next, small: name.len() as u16 }
}

const SWAPPED: ([u16; 100], [u16; 100]) = {
    let (mut one, mut other) = ([1; 100], [2; 100]);
    swap(&mut one, &mut other);
    (one, other)
};

fn main() {
    sizes!(0 1 7 8 9 127 128 129 130 135 136 137 191 192 193 199 200 255 256 257 1000 4095 4096 4097);
    println!();

    let mut one = record("a", None);
    let mut other = record("bc", Some(Box::new(record("d", None))));
    swap(&mut one, &mut other);
    println!("{} {} {} {}", one.flag, one.names[6], one.small, one.next.unwrap().names[0]);
    println!("{} {} {} {}", other.flag, other.names[6], other.small, other.next.is_none());
    println!("{} {}", SWAPPED.0[99], SWAPPED.1[0]);
}
