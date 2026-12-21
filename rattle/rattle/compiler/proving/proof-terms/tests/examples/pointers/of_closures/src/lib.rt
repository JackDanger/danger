// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pointers to closures. None of these leaves a goal.

#![dialect(Rust)]

const fn same(x: u8) -> u8 {
    x
}

/// A constant ends and doesn't panic, but its closures needn't.
pub const NEXT: fn(u8) -> u8 = |x| same(x) + 1;

const STEPS: &[fn(u8) -> u8] = &[|x| x, |x| same(x)];

static NAMED: (u8, fn(u8) -> u8, fn(u8) -> Option<u8>) = (1, |x| same(x), Some);

pub fn from_tables() -> Option<u8> {
    let mut value = NEXT(NAMED.0);
    if let [first, ..] = STEPS {
        value = first(value);
    }
    NAMED.2(NAMED.1(value))
}

/// Each closure needs a bound between its lifetimes, which holds at the pointer's.
pub fn related(slot: &mut &'static u8, value: &'static u8) {
    let keep: fn(&'static u8) -> &'static u8 = |it| it;
    let store: fn(&mut &'static u8, &'static u8) = |slot, it| *slot = it;
    store(slot, keep(value));
}

/// The closure doesn't use `Self: Words<'a>`, so its pointer needn't know `'a`.
pub trait Words<'a> {
    fn first(&self) -> &'a u8;

    fn measure(&self) -> u8 {
        let read: fn(&u8) -> u8 = |it| *it;
        read(self.first())
    }
}
