// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening a `dyn` by value, or one that borrows a local.

pub trait Count: Drop {
    fn get(&self) -> u8;

    fn twin(&self) -> Self;

    fn into_count(self) -> u8;
}

#[derive(Drop)]
pub struct View<'a>(&'a u8);

impl<'a> Count for View<'a> {
    fn get(&self) -> u8 {
        *self.0
    }

    fn twin(&self) -> View<'a> {
        View(self.0)
    }

    fn into_count(self) -> u8 {
        *self.0
    }
}

pub fn boxed_again<'a>(it: &(dyn Count + 'a)) -> Box<dyn Count + 'a> {
    Box::new(it.twin())
}

pub fn local_by_value(byte: u8) -> u8 {
    let boxed: Box<dyn Count + '_> = Box::new(View(&byte));
    boxed.into_count()
}

/// The loan ends in one arm's opening, and begins again for the join.
pub fn maybe_by_value(byte: u8, is_taken: bool) {
    let boxed: Box<dyn Count + '_> = Box::new(View(&byte));
    if is_taken {
        boxed.into_count();
    }
}

/// The loan ends inside the opening's scope, on two paths, and begins again in the next turn.
pub fn local_in_a_loop(mut byte: u8) -> u8 {
    loop {
        byte = {
            let view = View(&byte);
            let it: &dyn Count = &view;
            let twin = it.twin();
            if twin.get() == 0 {
                return it.get();
            }
            twin.get() / 2
        };
    }
}

pub trait Digit: Drop {
    fn into_digit(self) -> u8
        ensures { result < 10 };
}

pub fn digit_of(boxed: Box<dyn Digit>) -> u8
    ensures { result < 10 }
{
    boxed.into_digit()
}
