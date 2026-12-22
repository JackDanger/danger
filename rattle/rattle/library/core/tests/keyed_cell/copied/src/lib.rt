// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that holds a `Seen` can be cloned.

#![total]

use core::cell::Seen;

#[derive(Clone, Drop)]
pub struct Marked {
    pub count: u8,
    pub first: Seen<u32>,
}

pub fn twin(it: &Marked) -> Marked
    ensures { result ≡ it.now }
{
    it.clone()
}
