// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lifetime that is picked with a method's types may have to outlive one of the trait's.

trait Gives<T> {
    fn give(&self) -> T;
}

impl<'a> Gives<&'a u8> for &'a u8 {
    fn give(&self) -> &'a u8 {
        *self
    }
}

trait Keeps<'a> {
    fn keep<'b: 'a, G: Gives<&'b u8>>(&mut self, from: &G);
}

#[derive(Drop)]
struct One<'a>(&'a u8);

impl<'a> Keeps<'a> for One<'a> {
    fn keep<'b: 'a, G: Gives<&'b u8>>(&mut self, from: &G) {
        self.0 = from.give();
    }
}

/// Its impl has more lifetimes than the trait.
#[derive(Drop)]
struct Second<'x, 'y>(&'x u8, &'y u8);

impl<'x, 'y> Keeps<'y> for Second<'x, 'y> {
    fn keep<'b: 'y, G: Gives<&'b u8>>(&mut self, from: &G) {
        self.1 = from.give();
    }
}

fn calls(first: &u8) -> u8 {
    let (old, new) = (1, 2);
    let (mut one, mut second) = (One(&old), Second(first, &old));
    one.keep(&&new);
    second.keep(&&new);
    *one.0 ^ *second.0 ^ *second.1
}
