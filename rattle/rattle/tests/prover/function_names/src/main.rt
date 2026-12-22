// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's name needs no proof of a call unless it is called as a closure.

fn with_a_ghost(byte: u8) -> u8
    ghost hidden: { ℕ }
{
    byte
}

fn twice<T: Default>() -> (T, T) {
    let make = T::default;
    (make(), make())
}

fn main() -> u8 {
    let _uncalled = with_a_ghost;
    twice::<u8>().0
}
