// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A family may name a bound's type at a lifetime where MIR doesn't show it.

use core::ptr::NonNull;

pub trait Sheet {
    type Row<'r>;
}

pub trait Labeled {
    type With<T>;
}

pub struct Reader<'r, S>(&'r S);

impl<'r, S: Sheet> Labeled for Reader<'r, S> {
    type With<T> = Option<(fn() -> S::Row<'r>, T, *mut S::Row<'r>)>;
}

pub struct Watcher<'r, S>(&'r S);

impl<'r, S: Sheet> Labeled for Watcher<'r, S> {
    type With<T> = [(T, &'r dyn Fn(u8) -> S::Row<'r>); 2];
}

pub struct Marker<'r, S>(&'r S);

impl<'r, S: Sheet> Labeled for Marker<'r, S> {
    type With<T> = Result<NonNull<S::Row<'r>>, T>;
}

fn count<L: Labeled>(all: &[L::With<u16>]) -> usize {
    all.len()
}

pub fn none<'r, S: Sheet + 'r>() -> (usize, usize) {
    (count::<Reader<'r, S>>(&[]), count::<Watcher<'r, S>>(&[]))
}

pub fn no_marks<'r, S: Sheet + 'r>() -> usize {
    count::<Marker<'r, S>>(&[])
}
