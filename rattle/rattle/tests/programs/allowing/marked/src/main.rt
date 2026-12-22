// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A limit adds to its crate's mark, so `half` neither makes a system call nor panics.

#![never_panics]

fn half(number: u8) -> u8
    spec { λ run. limited_to (λ _ _. all_but system_calls) this-clauses run }
{
    number >> 1
}

fn main() -> u8 {
    half(84)
}
