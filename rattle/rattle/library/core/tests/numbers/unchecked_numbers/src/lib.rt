// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function makes the test that its unchecked call leaves out.
#![total]

pub fn next(count: u8) -> u8
    ensures { count < 255 → result ≡ count + 1 }
{
    if count < 255 { unsafe { count.unchecked_add(1) } } else { count }
}

pub fn gap(high: usize, low: usize) -> usize {
    if low <= high { unsafe { high.unchecked_sub(low) } } else { 0 }
}

pub fn opposite(number: i16) -> i16 {
    if number > -32768 { unsafe { number.unchecked_neg() } } else { 0 }
}

pub fn halved(number: i64, times: u32) -> i64 {
    if times < 64 { unsafe { number.unchecked_shr(times) } } else { 0 }
}

pub fn after(items: &[u8], index: usize) -> usize
    requires { index < length items.now }
{
    let _count = items.len();
    unsafe { index.unchecked_add(1) }
}
