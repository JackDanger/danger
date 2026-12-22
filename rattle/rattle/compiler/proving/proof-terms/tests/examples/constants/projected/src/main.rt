// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A computed value has a `usize` or an `isize` wherever an associated type stands for one.

trait Key {
    type Of;
}

impl Key for u8 {
    type Of = usize;
}

impl Key for i8 {
    type Of = isize;
}

impl<A: Key, B: Key> Key for (A, B) {
    type Of = ([A::Of; 2], u64, B::Of);
}

trait Nested: Key {
    type Inner: Key;
}

impl Nested for u8 {
    type Inner = (u8, i8);
}

struct Holder<K: Nested> {
    own: K::Of,
    absent: Option<K::Of>,
    inner: <K::Inner as Key>::Of,
}

const fn make() -> Holder<u8> {
    Holder {
        own: 3,
        absent: None,
        inner: ([1, 2], 4, -5),
    }
}

static HELD: Holder<u8> = make();

fn main() -> u8 {
    if HELD.own == 3 && HELD.absent.is_none() && HELD.inner.0[1] == 2 && HELD.inner.2 < 0 {
        7
    } else {
        0
    }
}
