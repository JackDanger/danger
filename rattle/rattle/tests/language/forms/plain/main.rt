// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small forms of plain code.

#![dialect(Rust)]

use std::primitive::u8 as Byte;

const MATCHES: bool = {
    extern crate core as library;
    library::matches!(1, 1)
};

mod u16 {
    pub fn widest() -> core::primitive::u16 {
        core::primitive::u16::MAX
    }
}

fn never(error: std::convert::Infallible) -> u64 {
    match error {}
}

fn main() {
    println!("{}", u64::try_from(7u8).unwrap_or_else(never));
    println!("{MATCHES} {} {}", Byte::MAX, u16::widest());
}
