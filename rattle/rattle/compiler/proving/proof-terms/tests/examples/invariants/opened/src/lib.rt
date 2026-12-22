// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct with a model is opened by the first use of a field, which gives the facts of all of them.

#![total]

use core::marker::Model;

pub struct Counts {
    items: [u32; 8],
}

impl Model for Counts {
    ghost Value = { List ℕ };
    ghost Counts = { λ items. items };
}

impl Counts {
    pub fn add(&mut self, index: usize, more: u32) {
        if index < 8 {
            self.items[index] = self.items[index].wrapping_add(more);
        }
    }

    pub fn first(&self) -> u32 {
        self.items[0]
    }
}

/// Nothing reads `stop`, but each sum needs its range.
#[derive(Drop)]
pub struct Span {
    start: usize,
    stop: usize,
    ghost has_one: { start < stop },
}

impl Model for Span {
    ghost Value = { ℕ };
    ghost Span = { λ start _. start };
}

pub fn behind_a_mut(span: &mut Span) -> usize {
    span.start + 1
}

pub fn in_an_element(spans: &mut [Span; 2]) -> usize {
    spans[1].start + 1
}

pub fn in_a_local(both: (u8, Span)) -> usize {
    both.1.start + 1
}

pub fn shared(all: &(Span, (Span, u8))) -> usize {
    (all.0.start + 1) ^ (all.1.0.start + 1)
}
