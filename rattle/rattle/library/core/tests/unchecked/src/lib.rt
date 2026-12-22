// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function makes the test that its unchecked call leaves out.
#![total]

use core::hint::{assert_unchecked, unreachable_unchecked};

pub fn element(items: &[u8], index: usize) -> u8 {
    if index < items.len() { unsafe { *items.get_unchecked(index) } } else { 0 }
}

pub fn clear(items: &mut [u8], place: usize) {
    if place < items.len() {
        unsafe { *items.get_unchecked_mut(place) = 0 };
    }
}

pub fn start(text: &str, len: usize) -> &str {
    if text.is_char_boundary(len) { unsafe { text.get_unchecked(..len) } } else { text }
}

pub fn content(value: Option<u8>) -> u8 {
    if value.is_some() { unsafe { value.unwrap_unchecked() } } else { 0 }
}

pub fn success(outcome: Result<u8, u8>) -> u8 {
    if outcome.is_ok() { unsafe { outcome.unwrap_unchecked() } } else { 0 }
}

pub fn character(code: u32) -> char {
    if code < 0xd800 { unsafe { core::char::from_u32_unchecked(code) } } else { '?' }
}

pub fn is_odd(number: u8) -> bool {
    match number % 2 {
        0 => false,
        1 => true,
        _ => unsafe { unreachable_unchecked() },
    }
}

pub fn digit(number: u8) {
    unsafe { assert_unchecked(number % 10 < 10) };
}
