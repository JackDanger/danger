// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type is `Unpin` where its `pin` field is, even if that field's impl names a lifetime.

use core::marker::PhantomPinned;

#[derive(Drop)]
struct Inner<'a, T>(&'a T, PhantomPinned);

impl<'a, T: 'a> Unpin for Inner<'a, T> {}

#[derive(Drop)]
struct Outer<'a, T>(pin Inner<'a, T>);

fn read<T: Unpin>(_it: &T) -> u8 {
    0
}

#[derive(Drop)]
struct Lasting<T>(T, PhantomPinned);

impl<T: 'static> Unpin for Lasting<T> {}

/// It isn't `Unpin`, so pinning one asks nothing of `T`.
#[derive(Drop)]
struct Around<T>(pin Lasting<T>);

impl<T> Around<T> {
    fn touch(&pin mut self) {}
}

fn main() -> u8 {
    let byte = 7u8;
    let mut around = Around(Lasting(&byte, PhantomPinned));
    around.touch();
    read(&Outer(Inner(&byte, PhantomPinned)))
}
