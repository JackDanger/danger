// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals whose types keep a bound that is for all lifetimes.

use std::cell::RefCell;

trait Source {
    fn bytes(&self) -> impl Iterator<Item = u8> + Drop;
}

trait Lender {
    type Lent<'a>: Drop
    where
        Self: 'a;

    fn lend(&self) -> Self::Lent<'_>;
}

#[derive(Drop)]
struct Byte(u8);

impl Source for Byte {
    #[total]
    fn bytes(&self) -> impl Iterator<Item = u8> + Drop {
        0..self.0
    }
}

impl Lender for Byte {
    type Lent<'a> = &'a u8;

    #[total]
    fn lend(&self) -> &u8 {
        &self.0
    }
}

#[derive(Drop)]
struct Sourced<S: Source>(S);

#[derive(Drop)]
struct Lending<L: Lender>(L);

thread_local! {
    static SOURCED: RefCell<Option<Sourced<Byte>>> = RefCell::new(None);
    static LENDING: RefCell<Option<Lending<Byte>>> = RefCell::new(None);
}

fn main() {
    SOURCED.set(Some(Sourced(Byte(1))));
    LENDING.set(Some(Lending(Byte(2))));
}
