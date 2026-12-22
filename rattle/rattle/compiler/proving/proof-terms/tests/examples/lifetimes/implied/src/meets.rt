// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl may lend through any of its lifetimes, and through any bound on a part of it.

use crate::{Named, Pet, Titled};

#[derive(Clone, Copy)]
struct Couple<'a, 'b> {
    first: &'a u8,
    second: &'b u8,
}

impl Named for Couple<'_, '_> {
    fn name(&self) -> &u8 {
        if *self.first == 0 { self.second } else { self.first }
    }
}

impl Titled for Couple<'_, '_> {}

#[derive(Drop)]
enum Either<A, B> {
    Left(A),
    Right(B),
}

impl<A: Named, B: Named> Named for Either<A, B> {
    fn name(&self) -> &u8 {
        match self {
            Either::Left(it) => it.name(),
            Either::Right(it) => it.name(),
        }
    }
}

fn name_of<T: Named>(it: &T) -> &u8 {
    it.name()
}

fn of_a_nested_meet<'a, T: Named>(it: &'a Either<Couple<'_, '_>, Either<&T, Pet<'_>>>) -> &'a u8 {
    name_of(it)
}

fn of_locals(first: u8, second: u8) -> u8 {
    let couple = Couple {
        first: &first,
        second: &second,
    };
    *couple.title()
}
