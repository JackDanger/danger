// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls whose `Self` has an associated type of one of the function's bounds.

pub trait Source {
    type Item: Drop;

    fn front(&self) -> Option<Self::Item>;
}

/// A closure's type has those of its captures.
pub fn front_or<S: Source>(source: &S, other: S::Item) -> S::Item {
    source.front().unwrap_or_else(|| other)
}

pub trait Weighed {
    fn weight(&self) -> u8 {
        0
    }
}

pub struct Peeked<S, T>(S, Option<T>);

impl<S: Source> Weighed for Peeked<S, S::Item> {}
