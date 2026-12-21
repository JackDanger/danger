// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's generic method is given one of the caller's bounds that holds only at `'a`.

#![dialect(Rust)]

pub trait Take<A> {
    fn take<I: IntoIterator<Item = A>>(&mut self, items: I);
}

pub struct Sink;

impl<T> Take<T> for Sink {
    fn take<I: IntoIterator<Item = T>>(&mut self, items: I) {
        for _ in items {}
    }
}

pub struct Bytes;

impl<'a> Take<&'a u8> for Bytes {
    fn take<I: IntoIterator<Item = &'a u8>>(&mut self, items: I) {
        Sink.take(items.into_iter().map(|it| *it));
    }
}

pub fn by_an_impl<'a, I: Iterator<Item = &'a u8>>(first: I, second: I) {
    Sink.take(first);
    Sink.take(second.copied());
}

pub fn by_a_bound<'a, I: Iterator<Item = &'a u8>, S: Take<u8>>(sink: &mut S, items: I) {
    sink.take(items.copied());
}

pub fn by_a_bound_at_it<'a, I: Iterator<Item = &'a u8>, S: Take<&'a u8>>(sink: &mut S, items: I) {
    sink.take(items.filter(|it| **it > 0));
}
