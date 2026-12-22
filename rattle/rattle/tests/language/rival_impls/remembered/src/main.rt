// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A fixed type chooses a named impl for one call. The next call, on the same value, gets the default.

trait Key {
    const KEY: u8;
}

impl Key for u8 {
    const KEY: u8 = 1;
}

impl Key for u8 as Second {
    const KEY: u8 = 2;
}

#[keyed_by(Key)]
struct Set<T: Key>(T);

trait Source {
    type Item;
}

impl Source for bool {
    type Item = u8;
}

trait Make {
    type Out;

    const KEY: u8;
}

impl<T: Key, S: Source<Item = T>> Make for (S,) {
    type Out = Set<T>;

    const KEY: u8 = T::KEY;
}

fn named<M: Make<Out = Set<Second>>>(_: &M) -> u8 {
    M::KEY
}

fn any<O, M: Make<Out = O>>(_: &M) -> u8 {
    M::KEY
}

fn main() -> u8 {
    let it = (true,);
    named(&it) * 10 + any(&it)
}
