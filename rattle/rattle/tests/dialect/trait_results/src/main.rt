// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits whose methods return `impl Trait`, and the reverse. The exit status is the first check that fails.

#![dialect(Rust)]

use std::ops::Range;

trait Shelf {
    fn weights(&self) -> impl Iterator<Item = u8>;

    fn above(&self, least: u8) -> impl Iterator<Item = u8> {
        self.weights().filter(move |it| *it > least)
    }
}

impl Shelf for Vec<u8> {
    fn weights(&self) -> impl Iterator<Item = u8> {
        self.iter().copied()
    }
}

impl Shelf for u8 {
    fn weights(&self) -> Range<u8> {
        0..*self
    }
}

fn count_heavy<S: Shelf>(shelf: &S) -> usize {
    shelf.above(2).count()
}

trait Gauge: Clone {
    fn read(&self) -> u8;

    fn first_of<I: IntoIterator>(&self, items: I) -> Option<I::Item> {
        items.into_iter().next()
    }

    fn plus_one(self) -> PlusOne<Self> {
        PlusOne(self)
    }

    fn plus_two(self) -> impl Gauge {
        self.plus_one().plus_one()
    }
}

#[derive(Clone)]
struct PlusOne<G>(G);

impl<G: Gauge> Gauge for PlusOne<G> {
    fn read(&self) -> u8 {
        self.0.read() + 1
    }

    fn first_of<I: IntoIterator>(&self, _: I) -> Option<I::Item> {
        None
    }
}

impl Gauge for u8 {
    fn read(&self) -> u8 {
        *self
    }
}

fn fixed(value: u8) -> impl Gauge {
    value
}

trait Source {
    fn get(&self) -> u8;
}

impl<F: Fn() -> u8> Source for F {
    fn get(&self) -> u8 {
        self()
    }
}

fn constant(value: u8) -> impl Source {
    move || value
}

trait Rows {
    type All<'a>: IntoIterator<Item = u8>
    where
        Self: 'a;

    fn all(&self) -> Self::All<'_>;

    fn unknown(&self) -> impl Iterator;
}

impl Rows for u8 {
    type All<'a> = Vec<u8>;

    fn all(&self) -> Vec<u8> {
        vec![*self, 2]
    }

    fn unknown(&self) -> impl Iterator {
        (0..*self).map(|it| vec![it])
    }
}

/// It drops associated types that the trait's bounds leave open.
fn measure<R: Rows>(rows: &R) -> (usize, u8) {
    (rows.unknown().count(), rows.all().into_iter().sum())
}

trait Sieve<'t> {
    fn kept<'a>(&self, bytes: &'a [u8]) -> impl Iterator<Item = u8>;

    fn after(&self, bytes: &[u8]) -> impl Iterator<Item = u8>;

    fn joined<'a>(&'a self, bytes: &'a [u8], tail: &'t [u8]) -> impl Iterator<Item = u8>;
}

/// No method writes the lifetimes that its trait does.
impl<'t> Sieve<'t> for u8 {
    fn kept(&self, bytes: &[u8]) -> impl Iterator<Item = u8> {
        bytes.iter().copied().filter(move |it| it > self)
    }

    fn after<'b>(&self, bytes: &'b [u8]) -> impl Iterator<Item = u8> {
        bytes.iter().copied().skip(*self as usize)
    }

    fn joined(&self, bytes: &[u8], tail: &[u8]) -> impl Iterator<Item = u8> {
        bytes.iter().copied().chain(tail.iter().copied())
    }
}

fn main() -> u8 {
    let checks = [
        count_heavy(&vec![1u8, 5, 9]) == 2,
        count_heavy(&4u8) == 1,
        fixed(1).plus_one().plus_two().read() == 4,
        fixed(1).first_of(3..5u8) == Some(3),
        fixed(1).plus_two().first_of(3..5u8).is_none(),
        constant(6).get() == 6,
        measure(&3u8) == (3, 5),
        2u8.kept(&[1, 5, 9]).count() == 2,
        1u8.after(&[1, 5, 9]).next() == Some(5),
        0u8.joined(&[1], &[2, 3]).count() == 3,
    ];

    for index in 0..checks.len() {
        if !checks[index] {
            return index as u8 + 1;
        }
    }
    0
}
