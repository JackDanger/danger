// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's inferred `Unpin` can't reach past its field's.

use core::marker::{PhantomData, PhantomPinned};

#[derive(Drop)]
struct Inner<'a>(&'a u8, PhantomPinned);

impl Unpin for Inner<'static> {}

/// That impl picks a lifetime, so this is never `Unpin`.
#[derive(Drop)]
struct Outer<'a>(pin Inner<'a>);

impl<'a> Outer<'a> {
    fn touch(&pin mut self) {}
}

fn moved(byte: &u8) {
    let mut first = Outer(Inner(byte, PhantomPinned));
    first.touch();
    let _second = first;
}

#[derive(Drop)]
struct Bounded<'a, T>(T, PhantomData<&'a u8>, PhantomPinned);

impl<'a, T: 'a> Unpin for Bounded<'a, T> {}

/// This is `Unpin` only if `T` is `'static`.
#[derive(Drop)]
struct Forever<T>(pin Bounded<'static, T>);

fn is_unpin<T: Unpin>(_it: &T) {}

fn short(it: &Forever<&u8>) {
    is_unpin(it)
}

fn main() {}
