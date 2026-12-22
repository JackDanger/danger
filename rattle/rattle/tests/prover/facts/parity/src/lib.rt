// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose model other crates know a fact of, though they can't see its field.

use core::marker::Model;

#[derive(Drop)]
pub struct Parity {
    count: u8,
}

impl Model for Parity {
    ghost Value = { ℕ };
    ghost Parity = { λ count. count % 2 };
    ghost facts = { λ bit. bit < 2 };
}

impl Parity {
    pub fn new(count: u8) -> Parity {
        Parity { count }
    }
}
