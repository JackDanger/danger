// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code that holds, wraps and passes on an associated type that takes a lifetime.

#![dialect(Rust)]

pub trait Source {
    fn pull(&mut self) -> u8;
}

pub trait Store {
    type Reader<'a>: Source;

    fn open(byte: &u8) -> Self::Reader<'_>;

    fn first(byte: &u8) -> u8 {
        Self::open(byte).pull()
    }
}

pub fn count<S: Store>(all: &[S::Reader<'_>], others: &mut [S::Reader<'_>]) -> bool {
    all.len() == others.len()
}

// An impl's type wraps its parameter's.

impl<R: Source> Source for Option<R> {
    fn pull(&mut self) -> u8 {
        match self {
            Some(reader) => reader.pull(),
            None => 0,
        }
    }
}

impl<S: Store> Store for Option<S> {
    type Reader<'a> = Option<S::Reader<'a>>;

    fn open(byte: &u8) -> Self::Reader<'_> {
        Some(S::open(byte))
    }
}

pub fn wrapped<S: Store>(byte: &u8) -> u8 {
    captured::<Option<S>>(byte)
}

// A closure captures, returns or takes one.

pub fn captured<S: Store>(byte: &u8) -> u8 {
    let mut reader = S::open(byte);
    let mut pull = || reader.pull();
    pull()
}

pub fn returned<'a, 'b, S: Store>(
    one: Option<&'a u8>,
    other: &'b u8,
) -> Option<(S::Reader<'a>, S::Reader<'b>)> {
    one.map(|byte| (S::open(byte), S::open(other)))
}

fn at_one<S: Store>(byte: &u8, visit: impl FnOnce(S::Reader<'_>) -> u8) -> Option<u8> {
    Some(S::open(byte)).map(visit)
}

pub fn taken<S: Store>(byte: &u8) -> Option<u8> {
    at_one::<S>(byte, |mut reader| reader.pull())
}

pub fn lent<S: Store>(byte: &u8, mut visit: impl FnMut(S::Reader<'_>) -> u8) -> Option<u8> {
    at_one::<S>(byte, &mut visit)
}

pub fn opened<S: Store>(byte: &u8, open: impl for<'a> Fn(&'a u8) -> S::Reader<'a>) -> bool {
    Some(byte).map(open).is_some()
}

// A generic method is given one, at a lifetime that another bound fixes.

pub trait Parse<'a> {
    fn parse<R: Source>(reader: R) -> Self;
}

fn parse<'a, R: Source, T: Parse<'a>>(reader: R) -> T {
    T::parse(reader)
}

pub fn parsed<'a, S: Store, T: Parse<'a>>(byte: &'a u8) -> (T, T) {
    (T::parse(S::open(byte)), parse(S::open(byte)))
}
