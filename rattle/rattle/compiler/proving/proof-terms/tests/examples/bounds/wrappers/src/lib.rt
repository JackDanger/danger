// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls that take an associated type or a supertrait from their own bounds.

pub trait Source {
    type Item;

    fn front(&self) -> Self::Item;
}

pub trait Reversible: Source {
    fn back(&self) -> Self::Item;
}

#[derive(Clone, Copy)]
pub struct Pairs<S>(S);

/// `Sync` has no witness in MIR, so it shifts the bound after it.
impl<S: Sync + Source> Source for Pairs<S> {
    type Item = (S::Item, S::Item);

    fn front(&self) -> Self::Item {
        (self.0.front(), self.0.front())
    }
}

impl<S: Sync + Reversible> Reversible for Pairs<S> {
    fn back(&self) -> Self::Item {
        (self.0.back(), self.0.back())
    }
}

fn first<S: Source>(source: &S) -> S::Item {
    source.front()
}

fn either<S: Reversible>(source: &S, is_last: bool) -> S::Item {
    if is_last { source.back() } else { source.front() }
}

pub fn first_two<S: Sync + Source>(source: &Pairs<S>) -> (S::Item, S::Item) {
    first(source)
}

pub fn last_four<T, S: Sync + Reversible<Item = T>>(source: &Pairs<Pairs<S>>) -> ((T, T), (T, T)) {
    either(source, true)
}
