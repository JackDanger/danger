// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A parameter's default can use the bounds on the parameters before it.

#![dialect(Rust)]

trait Source {
    type Item;

    fn item(&self) -> Self::Item;
}

impl Source for u8 {
    type Item = u8;

    fn item(&self) -> u8 {
        *self
    }
}

struct Peeked<S: Source, I = <S as Source>::Item>(S, I);

struct Wrapped<S: Source, P = Peeked<S>>(S, P);

enum Deep<S: Source, I = <<S as Source>::Item as Source>::Item>
where
    S::Item: Source,
{
    Unread(S),
    Read(I),
}

type Pair<S, I = <S as Source>::Item> = (S, I);

trait Rereader<S: Source>: Reader<S> {}

trait Reader<S: Source, I = <S as Source>::Item> {
    fn read(&self, source: S) -> I;
}

impl<S: Source> Reader<S> for () {
    fn read(&self, source: S) -> S::Item {
        source.item()
    }
}

impl<S: Source> Rereader<S> for () {}

trait Codec {
    type In;
    type Out;
}

impl Codec for bool {
    type In = u8;
    type Out = u8;
}

/// It has a parameter for `In`, which no use writes.
impl<C: Codec<Out = <C as Codec>::In>> Source for [C; 0] as Same {
    type Item = Option<C::In>;

    fn item(&self) -> Option<C::In> {
        None
    }
}

fn unwritten(peeked: Peeked<Same<bool>, u8>) -> u8 {
    peeked.1
}

fn unwrap<S: Source>(wrapped: Wrapped<S>) -> S::Item {
    wrapped.1.1
}

fn depth(deep: Deep<u8>) -> u8 {
    match deep {
        Deep::Unread(number) | Deep::Read(number) => number,
    }
}

fn reread<R: Rereader<S>, S: Source>(reader: R, source: S) -> S::Item {
    reader.read(source)
}

fn main() -> u8 {
    let peeked: Peeked<_> = Peeked(0u8, 1);
    let pair: Pair<u8> = (0, 2);
    peeked.1
        + pair.1
        + unwrap(Wrapped(0u8, Peeked(0u8, 3)))
        + depth(Deep::Read(4))
        + reread((), 5u8)
}
