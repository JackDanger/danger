// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes types, whose impl builds its value from them.

pub trait Size {
    fn size(&self) -> u8;
}

impl<T> Size for T {
    fn size(&self) -> u8 {
        1
    }
}

pub trait Wrap {
    type Of<X: Copy>: Size + Clone + Drop;

    fn wrap<X: Copy>(&self, it: X) -> Self::Of<X>;
}

/// The impl of `Clone` takes the length.
impl Wrap for u8 {
    type Of<X: Copy> = [X; 4];

    fn wrap<X: Copy>(&self, it: X) -> [X; 4] {
        [it; 4]
    }
}

/// The impl of `Size` needs the whole type to be live.
impl<'a, T> Wrap for &'a T {
    type Of<X: Copy> = (X, &'a T);

    fn wrap<X: Copy>(&self, it: X) -> (X, &'a T) {
        (it, *self)
    }
}

fn twice<W: Wrap>(with: &W) -> (impl Size + Drop, W::Of<u8>) {
    let first = with.wrap(1u8);
    (first.clone(), first)
}

pub fn arrays() -> u8 {
    let (hidden, shown) = twice(&0u8);
    hidden.size() | shown[0]
}

pub fn pairs(byte: u8) -> u8 {
    let borrowed = &byte;
    let (hidden, shown) = twice(&borrowed);
    hidden.size() | *shown.1
}
