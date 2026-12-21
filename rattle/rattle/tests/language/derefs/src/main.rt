// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a program's own types dereference to.
//!
//! Each part gives `true` if its results are right.

#![dialect(Rust)]

use core::ops::{DerefSlice, DerefStr, DerefUnsized, FromArray};

fn main() -> u8 {
    if !by_arguments() {
        return 1;
    }
    if !names() {
        return 2;
    }
    if !objects() {
        return 3;
    }
    if !arrays() {
        return 4;
    }
    0
}

// ---- A type's arguments decide

struct Holder<T>(T);

impl DerefSlice for Holder<&[u8]> {
    type Elem = u8;

    fn deref(&self) -> &[u8] {
        self.0
    }
}

impl DerefStr for Holder<&str> {
    fn deref(&self) -> &str {
        self.0
    }
}

fn by_arguments() -> bool {
    let (bytes, text) = (Holder("ab".as_bytes()), Holder("abc"));
    let lent: &str = &text;
    bytes[1] == b'b' && bytes.len() == 2 && text.len() == 3 && lent.len() == 3
}

// ---- A reference that is a struct

#[derive(Clone, Copy)]
struct RefName<'a>(&'a u8);

impl RefName<'_> {
    fn first(self) -> u8 {
        *self.0
    }
}

impl<'a, 'b> DerefUnsized<'a> for RefName<'b> {
    type Ref = RefName<'b>;

    fn deref(&'a self) -> RefName<'b> {
        *self
    }
}

struct NameBuffer(u8);

impl<'a> DerefUnsized<'a> for NameBuffer {
    type Ref = RefName<'a>;

    fn deref(&'a self) -> RefName<'a> {
        RefName(&self.0)
    }
}

fn lend(buffer: &NameBuffer) -> RefName<'_> {
    buffer
}

fn names() -> bool {
    let buffer = NameBuffer(7);
    let name = lend(&buffer);
    let again: RefName<'_> = &name;
    buffer.first() == 7 && (&*buffer).first() == 7 && again.first() == 7
}

// ---- A `dyn`

trait Shape {
    fn sides(&self) -> u8;
}

impl Shape for u8 {
    fn sides(&self) -> u8 {
        *self
    }
}

struct Polygon(u8);

impl<'a> DerefUnsized<'a> for Polygon {
    type Ref = &'a dyn Shape;

    fn deref(&'a self) -> &'a dyn Shape {
        &self.0
    }
}

fn objects() -> bool {
    let square = Polygon(4);
    let shape = &*square;
    square.sides() == 4 && shape.sides() == 4
}

// ---- An array's length is forgotten

struct Counted<T>(T, usize);

impl FromArray<Holder<[u8; 2]>> for Counted<u8> {
    fn from_array(source: Holder<[u8; 2]>) -> Self {
        Counted(source.0[0], 2)
    }
}

fn arrays() -> bool {
    let counted: Counted<u8> = Holder([5, 6]);
    counted.0 == 5 && counted.1 == 2
}
