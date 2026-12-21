// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic type whose reader is hidden and has a law, for `heights` to use.

use core::marker::Model;

#[derive(Drop)]
pub struct Pile<T> {
    items: Vec<T>,
}

impl<T> Model for Pile<T> {
    ghost Value = { List T };
    ghost Pile = { λ items. items };
}

impl<T> Pile<T> {
    #[total]
    pub fn of(items: Vec<T>) -> Self {
        Pile { items }
    }

    #[total]
    pub fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.items.len()
    }
}
