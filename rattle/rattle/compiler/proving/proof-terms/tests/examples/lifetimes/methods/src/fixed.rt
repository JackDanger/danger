// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound that names a lifetime holds only at that one, wherever it is used.

pub trait Source<'a> {
    fn next(&self) -> &'a u8;
}

pub trait Runner {
    fn run<T, F: FnOnce() -> T + Unconditional>(&self, work: F) -> T;
}

fn in_a_generic_method<'a, S: Source<'a>, R: Runner>(source: &S, runner: &R) -> &'a u8 {
    runner.run(|| source.next())
}

fn in_a_drop<'a, S: Source<'a> + Drop>(source: S) -> &'a u8 {
    let read = move || source.next();
    read()
}

/// The closure is dropped after `local`.
fn in_a_late_drop<'a, S: Source<'a> + Drop>(source: S) -> bool {
    let is_next;
    let local = 1u8;
    let wanted = &local;
    is_next = move || *source.next() == *wanted;
    is_next()
}

pub trait Peek {
    fn peek(&self) -> u8;
}

#[derive(Clone, Copy)]
pub struct Peeking<S>(S);

/// Only the bound has this lifetime.
impl<'a, S: Source<'a>> Peek for Peeking<S> {
    fn peek(&self) -> u8 {
        *self.0.next()
    }
}

impl<'a> Source<'a> for &'a u8 {
    fn next(&self) -> &'a u8 {
        *self
    }
}

fn in_an_impl<'a, S: Source<'a>>(given: &Peeking<S>) -> (u8, u8) {
    let local = 1u8;
    (given.peek(), Peeking(&local).peek())
}
