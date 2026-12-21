// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that several bounds share, and the lifetimes in them.

pub trait Source {
    type Item;

    fn front(&mut self) -> Option<Self::Item>;
}

pub trait Reversible: Source {
    fn back(&mut self) -> Option<Self::Item>;
}

pub trait Peek: Source {
    fn peek(&self) -> Option<Self::Item>;
}

pub trait IntoSource {
    type Item;
    type Source: Source<Item = Self::Item>;

    fn open(self) -> Self::Source;
}

#[derive(Clone, Copy)]
pub struct Single<'a>(Option<&'a u8>);

impl<'a> Source for Single<'a> {
    type Item = &'a u8;

    fn front(&mut self) -> Option<&'a u8> {
        self.0.take()
    }
}

impl<'a> Reversible for Single<'a> {
    fn back(&mut self) -> Option<&'a u8> {
        self.0.take()
    }
}

impl<'a> Peek for Single<'a> {
    fn peek(&self) -> Option<&'a u8> {
        self.0
    }
}

impl<'a> IntoSource for &'a u8 {
    type Item = &'a u8;
    type Source = Single<'a>;

    fn open(self) -> Single<'a> {
        Single(Some(self))
    }
}

/// Only a binding decides the `'a` of its impls, and the type itself holds a witness.
#[derive(Clone, Copy)]
pub struct Copies<S: Source>(S);

impl<'a, S: Source<Item = &'a u8>> Source for Copies<S> {
    type Item = u8;

    fn front(&mut self) -> Option<u8> {
        Some(*self.0.front()?)
    }
}

impl<'a, S: Source<Item = &'a u8> + Reversible> Reversible for Copies<S> {
    fn back(&mut self) -> Option<u8> {
        Some(*self.0.back()?)
    }
}

fn either<S: Reversible + Peek>(source: &mut S, takes: bool) -> Option<S::Item> {
    if takes { source.back() } else { source.peek() }
}

fn last<T, S: Reversible<Item = T>>(source: &mut S) -> Option<T> {
    source.back()
}

/// Its bounds hold only at its own `'a`.
fn passed_on<'a, C: IntoSource<Item = &'a u8>>(container: C) -> Option<u8>
where
    C::Source: Reversible + Peek + Copy,
{
    let mut source = container.open();
    either(&mut source, false);
    last(&mut Copies(source))
}

pub fn at_a_local(value: u8) -> Option<u8> {
    passed_on(&value)
}

fn ignore<F: Fn() -> bool>(_: &F) {}

/// The closure's type has `S::Item` only behind a reference.
pub fn captured<S: Source>(item: &Option<S::Item>) {
    ignore(&|| item.is_some());
}
