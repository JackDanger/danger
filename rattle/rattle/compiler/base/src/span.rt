// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places in source text.

ghost { from Rattle.base.specs.Span use Extent };

use std::marker::Model;

/// A range of bytes in a source file.
///
/// It counts from an origin: the start of the header or body that it is in. So moving an item
/// changes none of its spans, and none of the results that hold them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    start: u32,
    len: u32,
}

impl Model for Span {
    ghost Value = { Extent };

    ghost Span = {
        λ start len. record { start = start; len = len }
    };
}

impl Span {
    #[inline]
    pub fn new(start: u32, len: u32) -> Self
        ensures { result ≡ record { start = start; len = len } }
    {
        Span { start, len }
    }

    #[inline]
    pub fn start(self) -> u32
        ensures { result ≡ self.start }
    {
        self.start
    }

    #[inline]
    pub fn len(self) -> u32
        ensures { result ≡ self.len }
    {
        self.len
    }
}
