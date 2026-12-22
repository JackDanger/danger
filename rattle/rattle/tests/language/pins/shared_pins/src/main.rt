// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&pin const`. This exits with 0, or with the number of the case that failed.

#[derive(Drop)]
struct Fixed(u8);

impl !Unpin for Fixed {}

impl Fixed {
    fn get(&pin const self) -> u8 {
        self.0
    }

    fn number(self: &pin const Self, _other: &u8) -> &u8 {
        &self.0
    }

    fn plain(&self) -> u8 {
        self.0
    }

    fn set(&pin mut self, number: u8) -> u8 {
        self.0 = number;
        self.get()
    }
}

trait Peek {
    fn peek(&pin const self) -> u8;
}

impl Peek for Fixed {
    fn peek(&pin const self) -> u8 {
        self.get()
    }
}

#[derive(Drop)]
struct Tagged<T> {
    pin inner: T,
    tag: u8,
}

impl<T: Peek> Peek for Tagged<T> {
    fn peek(&pin const self) -> u8 {
        self.inner.peek().wrapping_add(self.tag)
    }
}

#[derive(Drop)]
enum Either {
    Held(pin Fixed),
    Loose(Fixed),
}

impl Peek for Either {
    fn peek(&pin const self) -> u8 {
        match self {
            Either::Held(fixed) if fixed.get() == 0 => 100,
            Either::Held(fixed) => fixed.get(),
            Either::Loose(fixed) => fixed.plain(),
        }
    }
}

fn sum(first: &pin const Fixed, second: &Fixed) -> u8 {
    first.get().wrapping_add(second.plain())
}

fn is_copied() -> bool {
    let fixed = Fixed(1);
    let (plain, pinned) = (&fixed, &pin const fixed);
    let copy = pinned;
    sum(pinned, copy) == 2 && sum(copy, plain) == 2 && fixed.get() == 1
}

fn weakens(fixed: &pin mut Fixed) -> bool {
    fixed.set(2) == 2 && sum(fixed, fixed) == 4 && fixed.set(3) == 3
}

fn projects() -> bool {
    let pin tagged = Tagged { inner: Fixed(1), tag: 2 };
    let Tagged { inner, tag } = &pin const tagged;
    let Tagged { inner: ref pin const again, .. } = tagged;
    tagged.peek() == 3 && inner.get() == 1 && *tag == 2 && again.get() == 1
}

/// A field with no `pin` binds as a `&mut`.
fn retags(tagged: &pin mut Tagged<Fixed>) -> bool {
    let Tagged { inner, tag } = tagged;
    core::mem::replace(tag, 5) == 2 && inner.set(4) == 4
}

fn matches() -> bool {
    let (zero, held, loose) = (Either::Held(Fixed(0)), Either::Held(Fixed(1)), Either::Loose(Fixed(2)));
    zero.peek() == 100 && held.peek() == 1 && loose.peek() == 2
}

fn is_captured() -> bool {
    let pin tagged = Tagged { inner: Fixed(7), tag: 0 };
    let pinned = &pin const tagged;
    let by_reference = || pinned.inner.get();
    let by_value = move || pinned.inner.get();
    by_reference() == 7 && by_value() == 7
}

fn may_move() -> bool {
    let mut number = 1u8;
    let seen = *&pin const number;
    core::mem::replace(&mut number, 2) == seen
}

fn main() -> u8 {
    if !is_copied() {
        1
    } else if !weakens(&pin mut Fixed(0)) {
        2
    } else if !projects() {
        3
    } else if !retags(&pin mut Tagged { inner: Fixed(1), tag: 2 }) {
        4
    } else if !matches() {
        5
    } else if !is_captured() {
        6
    } else if !may_move() {
        7
    } else {
        0
    }
}
