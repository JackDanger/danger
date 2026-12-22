// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic associated type that borrows, with a bound that lends from `self`.

pub trait Get: Drop {
    fn get(&self) -> &u8;
}

#[derive(Drop)]
pub struct Guard<'a>(&'a u8);

impl Get for Guard<'_> {
    fn get(&self) -> &u8 {
        self.0
    }
}

pub trait Lock {
    type Guard<'a>: Get
    where
        Self: 'a;

    fn lock(&self) -> Self::Guard<'_>;
}

impl Lock for u8 {
    type Guard<'a> = Guard<'a>;

    fn lock(&self) -> Guard<'_> {
        Guard(self)
    }
}

fn read<G: Get>(it: G) -> u8 {
    *it.get()
}

fn read_twice<L: Lock>(lock: &L) -> (u8, u8) {
    let guard = lock.lock();
    (*guard.get(), read(guard))
}

pub async fn read_later<L: Lock>(lock: &L) -> u8 {
    *lock.lock().get()
}

pub fn by_an_impl(n: u8) -> (u8, u8) {
    read_twice(&n)
}

/// The same, for a type that a `for<'a>` bound leaves open.
pub trait Parse<'a> {
    type Out: Get;

    fn parse(from: &'a u8) -> Self::Out;
}

impl<'a> Parse<'a> for bool {
    type Out = Guard<'a>;

    fn parse(from: &'a u8) -> Guard<'a> {
        Guard(from)
    }
}

fn parsed<P: for<'a> Parse<'a>>(n: u8) -> u8 {
    *P::parse(&n).get()
}

pub fn by_an_open_type() -> u8 {
    parsed::<bool>(1)
}
