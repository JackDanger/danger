// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::marker::Model;

/// A box that a contract sees as its contents.
#[derive(Drop)]
pub(crate) struct Boxed<V> {
    contents: Box<V>,
}

impl<V> Model for Boxed<V> {
    ghost Value = { V };

    ghost Boxed = {
        λ contents. contents
    };
}

impl<V: Drop> Boxed<V> {
    pub(crate) fn new(value: V) -> Self
        ensures { result ≡ value }
    {
        Boxed {
            contents: Box::new(value),
        }
    }

    pub(crate) fn contents(&self) -> &V
        ensures { result.now ≡ self.now }
    {
        &self.contents
    }
}
