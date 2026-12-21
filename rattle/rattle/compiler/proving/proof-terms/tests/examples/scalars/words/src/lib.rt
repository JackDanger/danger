// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's operators on words panic only at the target's own width.

#![dialect(Rust)]
#![total]

pub fn one_more(bytes: &[u8]) -> usize {
    bytes.len() + 1
}

pub fn next(a: usize, b: usize) -> usize {
    if a < b { a + 1 } else { 0 }
}

pub fn next_signed(a: isize, b: isize) -> isize {
    if a < b { a + 1 } else { 0 }
}

pub fn small(a: isize) -> isize {
    if -1000 < a && a < 1000 { -a * 3 - 7 } else { 0 }
}

pub fn shifted(a: usize, n: u32) -> usize {
    if n < 32 { a >> n } else { 0 }
}

pub fn product(a: usize, b: usize) -> usize
    panics_only_if { 2 ^ usize_bits ≤ a * b }
{
    a * b
}

pub fn scaled(a: isize, n: u64) -> isize
    panics_only_if { 32 ≤ n }
{
    a << n
}
