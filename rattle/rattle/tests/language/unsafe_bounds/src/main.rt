// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound on an `unsafe trait` with no ghost member is no part of a struct's identity.

unsafe trait Tag {
    fn get(&self) -> u8;
}

trait Left: Tag {}

trait Right: Tag {}

unsafe impl Tag for u8 {
    fn get(&self) -> u8 {
        *self
    }
}

impl Left for u8 {}

impl Right for u8 {}

#[derive(Drop)]
struct Tagged<A: Tag>(A);

impl<A: Tag> Tagged<A> {
    fn which(&self) -> u8 {
        self.0.get()
    }
}

trait Later {
    fn which(&self) -> u8;
}

impl<T> Later for T {
    fn which(&self) -> u8 {
        2
    }
}

fn left<A: Left>(_: &Tagged<A>) {}

fn right<A: Right>(_: &Tagged<A>) {}

fn both<A: Left + Right>(tagged: &Tagged<A>) -> u8 {
    left(tagged);
    right(tagged);
    tagged.which()
}

fn main() -> u8 {
    let tagged = Tagged(1u8);
    both(&tagged)
}
