// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A Rattle macro's arithmetic is checked when a module in the Rust dialect calls it.

macro_rules! next {
    ($value:expr) => { $value + 1 };
}

mod ported {
    #![dialect(Rust)]

    pub fn next(value: u8) -> u8 {
        next!(value)
    }
}

fn main() -> u8 {
    ported::next(255)
}
