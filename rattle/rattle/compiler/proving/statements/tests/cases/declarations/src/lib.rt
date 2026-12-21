// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations that neither core nor the programs have.

/// Its name depends on a witness.
pub struct Guarded<'a, T: Drop + Send>(pub &'a mut T);

pub fn at_an_impl(guarded: Guarded<'_, Box<u8>>) {}

pub fn at_a_bound<T: Drop + Send>(guarded: Guarded<'_, T>) {}

/// Its constructors are declared after the specs, since a field's values are written there.
pub enum Holder {
    Nothing,
    Counted(Count),
}

pub struct Count(u8);

impl core::marker::Model for Count {
    ghost Value = { ℕ };
    ghost Count = { λ count. count };
}

pub enum Chain<'a, T> {
    End(&'a [T]),
    Link(T, Box<Chain<'a, T>>),
}

pub struct Span<T> {
    pub start: usize,
    pub end: usize,
    pub label: T,
    ghost is_ordered: { start ≤ end },
}

pub trait Source {
    type Item;
}

impl Source for u8 {
    type Item = bool;
}

pub struct Buffered<S: Source> {
    pub source: S,
}

/// Its fields' types take a witness, which their values don't depend on.
pub struct Sources<S: Source> {
    pub any: Buffered<S>,
    pub bytes: Buffered<u8>,
}

pub fn byte<S: Source>(sources: &Sources<S>) -> u8
    ensures { result ≡ sources.now.bytes.source }
{
    sources.bytes.source
}
