// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields that take a part of a bound.

#![dialect(Rust)]

pub mod borrowed;
pub mod copied;

pub trait Source {
    type Item;

    fn next(&mut self) -> Option<Self::Item>;
}

pub struct Peeking<S: Source> {
    source: S,
    ahead: Option<S::Item>,
}

impl<S: Source> Source for Peeking<S> {
    type Item = S::Item;

    fn next(&mut self) -> Option<S::Item> {
        std::mem::replace(&mut self.ahead, self.source.next())
    }
}

pub struct Lone<'a>(&'a u8);

impl<'a> Source for Lone<'a> {
    type Item = &'a u8;

    fn next(&mut self) -> Option<&'a u8> {
        Some(self.0)
    }
}

/// Its MIR doesn't need the impl that gives the field's type.
pub fn ignore(_: &Peeking<Lone<'_>>) {}

/// Only the bound gives the field's lifetime, which passing the struct on doesn't need.
pub fn pass_on<'a, S: Source<Item = &'a u8>>(it: &mut Peeking<S>) -> Option<&'a u8> {
    it.next()
}

/// The outer one's item comes through an impl.
pub fn has_two<S: Source>(it: &Peeking<Peeking<S>>) -> bool {
    it.ahead.is_some() && it.source.ahead.is_some()
}

/// The bound fixes the item, so the function never names it.
pub fn byte<S: Source<Item = u8>>(it: &Peeking<S>) -> Option<u8> {
    it.ahead
}

pub struct Lent<'a>(Option<&'a u8>);

impl<'a> Source for Lent<'a> {
    type Item = &'a u8;

    fn next(&mut self) -> Option<&'a u8> {
        self.0.take()
    }
}

pub fn lent<'a>(it: &Peeking<Lent<'a>>) -> Option<&'a u8> {
    it.ahead
}

pub struct Counted<S: Source> {
    pub item: S::Item,
    pub count: u8,
    pub ghost is_small: { count < 9 },
}

pub fn counted<S: Source>(item: S::Item) -> Counted<S>
    ensures { result.item ≡ item }
{
    Counted { item, count: 0 }
}

pub enum List<S: Source> {
    Empty,
    Link(S::Item, Box<List<S>>),
}

pub fn head<S: Source>(list: &List<S>) -> Option<&S::Item> {
    match list {
        List::Empty => None,
        List::Link(item, _) => Some(item),
    }
}

pub trait Key: Copy {
    fn number(self) -> u8;
}

pub trait Rules {
    type Key: Key;
}

#[derive(Clone, Copy)]
pub struct Keyed<K: Key>(K);

/// Its field takes a witness from the bound too.
pub struct Engine<R: Rules>(Keyed<R::Key>);

impl<R: Rules> Clone for Engine<R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<R: Rules> Copy for Engine<R> {}

pub fn number<R: Rules>(engine: &Engine<R>) -> u8 {
    engine.0.0.number()
}

/// The real type of what it returns is a field too.
pub fn bytes<I: IntoIterator<Item = u8>>(items: I) -> impl Iterator<Item = u8> {
    items.into_iter()
}

struct Numbered<I: Iterator> {
    peeked: Option<I::Item>,
    line: u32,
}

// Nothing here uses the impl that gives the field's type.
fn only_passed(_it: &Numbered<core::ops::Range<u8>>) {}
