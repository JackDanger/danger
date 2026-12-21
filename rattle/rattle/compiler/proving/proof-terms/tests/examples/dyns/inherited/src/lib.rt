// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` may fix an associated type of a supertrait.

pub trait Source {
    type Item;

    fn first(&self) -> Self::Item;
}

pub trait Keyed: Source {
    type Key;

    fn find(&self, key: Self::Key) -> Option<Self::Item>;
}

pub trait Sink: Source {
    fn put(&mut self, item: Self::Item);
}

pub trait Both: Keyed + Sink {
    fn entry(&self) -> (Self::Key, Self::Item);
}

pub trait OfBytes: Keyed<Item = u8> {
    fn last(&self) -> (Self::Key, Self::Item);
}

impl Source for u8 {
    type Item = u8;

    fn first(&self) -> u8 {
        *self
    }
}

impl Keyed for u8 {
    type Key = bool;

    fn find(&self, key: bool) -> Option<u8> {
        if key { Some(*self) } else { None }
    }
}

impl Sink for u8 {
    fn put(&mut self, item: u8) {
        *self = item;
    }
}

impl Both for u8 {
    fn entry(&self) -> (bool, u8) {
        (true, *self)
    }
}

impl OfBytes for u8 {
    fn last(&self) -> (bool, u8) {
        (true, *self)
    }
}

pub fn put_first<T>(sink: &mut dyn Sink<Item = T>) {
    let item = sink.first();
    sink.put(item);
}

pub fn by_two_routes(both: &dyn Both<Item = u8, Key = bool>) -> u8 {
    both.entry().1
}

pub fn fixed_in_part(bytes: &dyn OfBytes<Key = bool>) -> Option<u8> {
    bytes.find(bytes.last().0)
}

pub fn all(mut byte: u8) -> (u8, Option<u8>) {
    put_first(&mut byte);
    (by_two_routes(&byte), fixed_in_part(&byte))
}

pub fn both_ends(items: &mut dyn DoubleEndedIterator<Item = u8>) -> (Option<u8>, Option<u8>) {
    (items.next(), items.next_back())
}

pub fn skipping(
    items: &mut (dyn DoubleEndedIterator<Item = u8> + Drop),
) -> (Option<u8>, Option<u8>) {
    (items.nth(1), items.nth_back(1))
}
