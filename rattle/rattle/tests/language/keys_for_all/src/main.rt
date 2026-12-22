// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for<..>` bound whose generic associated type comes from an impl for its argument.

pub trait Reference: Copy {
    type At<'a>: Copy
    where
        Self: 'a;
}

impl Reference for &u8 {
    type At<'a> = &'a u8 where Self: 'a;
}

pub trait Query: Reference {
    fn is<'a>(self, other: Self::At<'a>) -> bool
    where
        Self: 'a;
}

impl Query for &u8 {
    fn is<'a>(self, other: &'a u8) -> bool
    where
        Self: 'a,
    {
        *self == *other
    }
}

pub trait Lend<R: Reference> {
    fn lend<'a>(&'a self) -> R::At<'a>
    where
        R: 'a;
}

pub trait Key<R: Query>: Lend<R> {}

impl<'q> Lend<&'q u8> for u8 {
    fn lend<'a>(&'a self) -> &'a u8
    where
        &'q u8: 'a,
    {
        self
    }
}

impl<'q> Key<&'q u8> for u8 {}

fn is_match<K: Key<Q>, Q: Query>(query: Q, key: &K) -> bool {
    query.is(<K as Lend<Q>>::lend(key))
}

fn is_seven<K: for<'q> Key<&'q u8>>(key: &K) -> bool {
    let seven = 7u8;
    is_match(&seven, key)
}

fn main() -> u8 {
    if is_seven(&7u8) && !is_seven(&8u8) { 0 } else { 1 }
}
