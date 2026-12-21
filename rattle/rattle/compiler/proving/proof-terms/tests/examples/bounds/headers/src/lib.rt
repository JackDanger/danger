// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Headers whose types reach through an impl, or hold one.

pub trait Source {
    type Item;

    fn front(&self) -> Option<Self::Item>;
}

pub trait Reversible: Source {
    fn back(&self) -> Option<Self::Item>;
}

pub struct Same<S>(S);

/// Only a binding fixes `T`.
impl<T, S: Source<Item = T>> Source for Same<S> {
    type Item = T;

    fn front(&self) -> Option<T> {
        self.0.front()
    }
}

impl<T, S: Reversible<Item = T>> Reversible for Same<S> {
    fn back(&self) -> Option<Self::Item> {
        self.0.back()
    }
}

pub trait Skippable: Source {
    fn nothing(&self) -> Option<Self::Item>;
}

/// Its supertrait's witness is its own bound.
impl<S: Source> Skippable for S {
    fn nothing(&self) -> Option<Self::Item> {
        None
    }
}

pub struct Empty<T>(T);

impl<T: Drop> Source for Empty<T> {
    type Item = T;

    fn front(&self) -> Option<T> {
        None
    }
}

/// Its type holds a witness of `Source`, which here holds a built-in one of `Drop`.
pub struct Reader<S: Source>(S);

pub fn of_byte() -> Reader<Empty<u8>> {
    Reader(Empty(1))
}

pub fn of_parts(byte: &mut u8) -> Reader<Empty<(&mut u8, [bool; 1])>> {
    Reader(Empty((byte, [true])))
}

#[derive(Clone, Copy)]
pub struct Flag(bool);

pub fn of_flag() -> Reader<Empty<Flag>> {
    Reader(Empty(Flag(true)))
}

/// A body has to have the types that the headers state.
pub fn read_each(byte: &mut u8) {
    let Reader(Empty(_byte)) = of_byte();
    let Reader(Empty(_parts)) = of_parts(byte);
    let Reader(Empty(_flag)) = of_flag();
}

pub trait Input {
    fn current(&mut self) -> &mut u8;
}

pub trait Message {
    fn size(&self) -> u8;

    /// Its own bound has a hidden lifetime.
    fn decode<I: Input>(input: &mut I);

    fn capacity(&self) -> u8 {
        self.size()
    }
}

impl<M: Message> Message for Same<M> {
    fn size(&self) -> u8 {
        self.0.size()
    }

    fn decode<I: Input>(_: &mut I) {}
}
