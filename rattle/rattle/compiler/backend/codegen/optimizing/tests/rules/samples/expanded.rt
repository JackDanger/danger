// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::cmp::Ordering;

pub enum Kind {
    A,
    B,
    C,
    D,
    E,
}

pub fn stays_long(a: u64, b: u64) -> u64 {
    a / (b | 1)
}

pub fn filled(call: fn(&mut [u32; 24])) {
    call(&mut [0; 24]);
    call(&mut [0; 24]);
}

pub unsafe fn is_remainder(from: *const u32, to: *mut u32) {
    for at in 0..24 {
        unsafe { *to.add(at) = *from.add(at) };
    }
}

pub fn is_selected(a: (u64, u64), b: (u64, u64), to: &mut u64) {
    match a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)) {
        Ordering::Less => *to = 1,
        Ordering::Equal => *to = 5,
        Ordering::Greater => *to ^= 9,
    }
}

pub fn takes_address(kind: &Kind) -> &'static str {
    match kind {
        Kind::A => "a",
        Kind::B => "bb",
        Kind::C => "ccc",
        Kind::D => "dddd",
        Kind::E => "eeeee",
    }
}

pub fn divided_number(by: u64) -> u64 {
    1_000_000 / (by | 1)
}
