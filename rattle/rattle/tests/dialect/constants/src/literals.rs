// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A literal too wide for its type keeps its low bits, as rustc gives it with lints capped.

#[allow(overflowing_literals)]
const CLEARED: i32 = 0x100000000;
#[allow(overflowing_literals)]
const HIGH: i32 = 0x200000004;

#[allow(overflowing_literals)]
pub fn check() {
    let byte: u8 = 300;
    let signed: i8 = 200;
    let negated: i8 = -129;
    let wide: u16 = 0x1_0005;
    assert!(CLEARED == 0 && HIGH == 4);
    assert!(byte == 44 && signed == -56 && negated == 127 && wide == 5);
}
