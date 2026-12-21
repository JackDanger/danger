// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` or a future, at arguments that borrow.

#![dialect(Rust)]

fn one<T>(item: T) -> impl Iterator<Item = T> {
    std::iter::once(item)
}

pub fn at_a_reference(item: &u8) -> Vec<&u8> {
    one(item).collect()
}

fn not(test: impl Fn(&u8) -> bool) -> impl Fn(&u8) -> bool {
    move |item| !test(item)
}

pub fn captured(item: Option<&u8>, limit: &u8) -> bool {
    let is_above = not(not(|it| *it > *limit));
    item.is_some_and(|it| is_above(it))
}

pub fn after_first<'a, I: Iterator<Item = &'a u8>>(items: I) -> impl Iterator<Item = &'a u8> {
    items.skip(1)
}

pub struct Limit<'a>(&'a u8);

impl Limit<'_> {
    fn range_from(&self, start: u8) -> impl Iterator<Item = u8> {
        start..*self.0
    }

    pub fn returned_by_a_closure(&self, start: Option<u8>) -> bool {
        start.map(|it| self.range_from(it)).is_some()
    }
}

async fn keep<T>(item: T) -> T {
    item
}

pub async fn awaited(item: &u8) -> u8 {
    *keep(item).await
}

trait Absorb {
    fn absorb(&mut self, _more: u8) {}
}

impl Absorb for u8 {}

fn absorbing() -> impl Absorb + Drop {
    1u8
}

fn hidden_twice() -> impl Absorb + Drop {
    absorbing()
}

fn first<I: Iterator>(mut all: I) -> impl Iterator<Item = I::Item> {
    all.next().into_iter()
}

fn each<I: IntoIterator>(all: I) -> impl Iterator<Item = I::Item> {
    all.into_iter()
}

/// Its real type has `'a` only through the others' associated types.
pub fn projected<'a>(all: &'a [u8]) -> impl Iterator<Item = &'a u8> {
    each(each(all)).chain(first(first(all.iter().rev())))
}
