// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Outer` would move a pinned `Inner`, which is `Unpin` only at `'static`.

use core::marker::PhantomPinned;

#[derive(Drop)]
struct Inner<'a>(&'a u8, PhantomPinned);

impl Unpin for Inner<'static> {}

#[derive(Drop)]
struct Outer<'a>(pin Inner<'a>);

impl<'a> Unpin for Outer<'a> {}

impl<'a> Inner<'a> {
    fn read(&pin mut self) -> u8 {
        *self.0
    }
}

impl<'a> Outer<'a> {
    fn read(&pin mut self) -> u8 {
        self.0.read()
    }
}

fn main() -> u8 {
    let byte = 7u8;
    let mut first = Outer(Inner(&byte, PhantomPinned));
    first.read();
    let mut moved = first;
    moved.read()
}
