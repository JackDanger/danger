// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` is its real type, under another name.

#![dialect(Rust)]

use std::collections::BTreeSet;
use std::iter::Peekable;
use std::ops::Deref;

pub trait Tag: Copy {
    const NONE: Self;
    const WIDTH: usize = 1;

    fn number(self) -> u8;

    fn both(self) -> [Self; 2] {
        [self, self]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Private(u8);

impl Tag for Private {
    const NONE: Self = Private(0);
    const WIDTH: usize = 7;

    fn number(self) -> u8 {
        self.0
    }

    fn both(self) -> [Self; 2] {
        [self, Private(9)]
    }
}

pub fn tags() -> Vec<impl Tag> {
    vec![Private(1), Private(2)]
}

pub fn sorted() -> BTreeSet<impl Tag + Ord> {
    let mut all = BTreeSet::new();
    all.insert(Private(5));
    all.insert(Private(4));
    all
}

pub fn borrowed(number: &u8) -> &impl PartialEq<u8> {
    number
}

pub fn boxed() -> impl Deref<Target = impl Tag> {
    Box::new(Private(6))
}

pub fn large<'a>(all: &'a [u8], _unused: &u8) -> Peekable<impl Iterator<Item = u8> + 'a> {
    all.iter().copied().filter(|it| *it > 1).peekable()
}

/// Its `Iterator` is a part of two witnesses.
pub fn doubled<I>(all: I) -> impl DoubleEndedIterator<Item = u8> + ExactSizeIterator
where
    I: DoubleEndedIterator<Item = u8> + ExactSizeIterator,
{
    all.map(|it| it * 2)
}

pub struct Test<F: Fn(&u8) -> bool>(pub F);

pub fn above(least: u8) -> Test<impl Fn(&u8) -> bool> {
    Test(move |it: &u8| *it > least)
}

pub fn byte() -> impl Clone {
    1u8
}

pub trait Store {
    type Row<'a>: ToString
    where
        Self: 'a;

    fn first(&self) -> Self::Row<'_>;

    fn all(&self) -> impl Iterator<Item = u8>;

    async fn count(&self) -> usize;

    fn with(self, row: u8) -> impl Store;
}

struct Rows(Vec<u8>);

impl Store for Rows {
    type Row<'a> = &'a u8;

    fn first(&self) -> &u8 {
        &self.0[0]
    }

    fn all(&self) -> impl Iterator<Item = u8> {
        self.0.iter().map(|it| it + 1)
    }

    async fn count(&self) -> usize {
        self.0.len()
    }

    fn with(mut self, row: u8) -> impl Store {
        self.0.push(row);
        self
    }
}

pub async fn open(rows: &[u8]) -> Option<impl Store> {
    rows.first()?;
    Some(Rows(rows.to_vec()))
}

pub const fn adder(step: u16) -> impl Fn(u16) -> u16 + Copy + Sync {
    move |it| it + step
}

const fn size<T>(_: &T) -> usize {
    std::mem::size_of::<T>()
}

pub const ADDER_SIZE: usize = size(&adder(0));
