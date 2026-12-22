// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No code here points to what it defines for `meter`.

#[unsafe(defines(meter::scale))]
fn scale(reading: u8) -> u8 {
    reading * 5
}

#[unsafe(defines(meter::offset))]
fn offset() -> u8 {
    only_called() + 1
}

#[inline(never)]
fn only_called() -> u8 {
    2
}

#[inline(never)]
fn pointed_to() -> u8 {
    9
}

#[inline(never)]
fn read(source: fn() -> u8) -> u8 {
    source()
}

fn main() -> u8 {
    meter::adjusted(read(pointed_to))
}
