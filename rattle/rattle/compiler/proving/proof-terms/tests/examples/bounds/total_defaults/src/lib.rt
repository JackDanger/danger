// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Default bodies that end, so that total code can use an impl that inherits them.

#![total]

pub trait Source {
    fn next(&mut self) -> u8;

    fn hint(&self) -> usize {
        0
    }

    fn skip(&mut self) -> u8 {
        if self.hint() == 0 {
            self.next();
        }
        self.last()
    }

    fn last(&self) -> u8;
}

pub trait Peek: Source {
    fn peek(&self) -> usize {
        let hint = || self.hint();
        hint()
    }
}

#[derive(Drop)]
pub struct Ones;

impl Source for Ones {
    fn next(&mut self) -> u8 {
        1
    }

    fn last(&self) -> u8 {
        1
    }
}

impl Peek for Ones {}

pub fn second<S: Source>(source: &mut S) -> u8 {
    source.skip()
}

pub fn peeked<S: Peek>(source: &S) -> usize {
    source.peek()
}

pub fn of_ones() -> (u8, usize, u8) {
    let mut ones = Ones;
    (second(&mut ones), peeked(&ones), ones.skip())
}

/// A `Copy` type's drop counts as total.
pub trait Spent: Drop {
    fn is_spent(&self) -> bool {
        false
    }
}

impl Spent for u8 {}

pub fn spend<T: Spent>(it: T) -> bool {
    it.is_spent()
}

pub fn of_a_byte() -> bool {
    spend(1u8)
}

/// A method that may panic still ends, and so do the defaults that rest on it.
pub struct Fragile<S>(S);

impl<S: Source> Source for Fragile<S> {
    fn next(&mut self) -> u8
        panics_only_if { ⊤ }
    {
        1
    }

    fn last(&self) -> u8 {
        self.0.last()
    }
}

impl<S: Source> Peek for Fragile<S> {}
