// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declares two functions. It points to one and only calls the other.

unsafe extern "Rattle" {
    pub safe fn scale(reading: u8) -> u8;

    pub safe fn offset() -> u8;
}

#[inline(never)]
fn apply(rule: fn(u8) -> u8, reading: u8) -> u8 {
    rule(reading)
}

pub fn adjusted(reading: u8) -> u8 {
    apply(scale, reading) + offset()
}
