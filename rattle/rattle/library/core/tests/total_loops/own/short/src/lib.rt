// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

use core::marker::Model;
use core::slice::Iter;

#[derive(Drop)]
pub struct Short<'a>(&'a [u8]);

impl<'a> Model for Short<'a> {
    ghost Value = { List ℕ };
    ghost Short = { λ bytes. bytes.now };
}

impl<'a> IntoIterator for Short<'a> {
    type Item = &'a u8;
    type IntoIter = Iter<'a, u8>;

    /// Another crate can't see the field, so only this tells it that the list is finite.
    ghost into_iter_gives = { λ it made. (made ≡ it) × (length it < specs.endless) };

    fn into_iter(self) -> Iter<'a, u8> {
        self.0.iter()
    }
}
