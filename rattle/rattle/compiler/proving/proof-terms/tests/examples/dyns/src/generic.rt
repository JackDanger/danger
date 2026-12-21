// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn`'s trait may have bounds, lifetimes, constants and generic supertraits.

use std::boxed::Box;

pub trait Source {
    type Item: Drop;

    fn next(&mut self) -> Option<Self::Item>;
}

impl Source for u8 {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        Some(*self)
    }
}

pub fn skip<T: Drop>(source: &mut dyn Source<Item = T>) {
    source.next();
}

pub trait Sink<T: Drop> {
    fn put(&self, value: T);
}

pub trait Bytes<const N: usize>: Sink<[u8; N]> {
    fn first(&self) -> [u8; N];
}

impl<T: Drop> Sink<T> for u8 {
    fn put(&self, value: T) {}
}

impl Bytes<2> for u8 {
    fn first(&self) -> [u8; 2] {
        [*self, 0]
    }
}

pub fn echo<const N: usize>(bytes: &dyn Bytes<N>) {
    bytes.put(bytes.first())
}

pub trait Pick<'a> {
    fn pick<'b>(&self, long: &'a u8, short: &'b u8) -> &'b u8
    where
        'a: 'b;
}

impl<'a> Pick<'a> for u8 {
    fn pick<'b>(&self, long: &'a u8, short: &'b u8) -> &'b u8
    where
        'a: 'b,
    {
        if *self > 0 { long } else { short }
    }
}

pub fn pick_at<'a>(picker: &dyn Pick<'a>, long: &'a u8) -> u8 {
    let short = 1;
    *picker.pick(long, &short)
}

pub fn pick_at_any(picker: &dyn for<'a> Pick<'a>) -> u8 {
    let (long, short) = (1, 2);
    *picker.pick(&long, &short)
}

pub fn first<'a>(bytes: &mut dyn Iterator<Item = &'a u8>) -> Option<&'a u8> {
    bytes.next()
}

/// This calls the box's own impl.
pub fn first_in_box<'a>(bytes: &mut Box<dyn Iterator<Item = &'a u8> + Drop + 'a>) -> Option<&'a u8> {
    bytes.next()
}

pub fn make_each() -> u8 {
    let (mut byte, long) = (1u8, 2);
    skip::<u8>(&mut byte);
    echo::<2>(&byte);
    pick_at(&byte, &long) ^ *byte.pick(&long, &byte)
}
