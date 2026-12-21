// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// For now, a call through a `dyn for<..>` can't name a type that the `dyn` leaves open.

#![dialect(Rust)]

trait Wraps {
    type Wrapped<U>;

    fn wrap<U>(self) -> Self::Wrapped<U>;
    fn unwrap<U>(wrapped: Self::Wrapped<U>) -> Self;
}

impl<'a> Wraps for &'a u8 {
    type Wrapped<U> = &'a u8;

    fn wrap<U>(self) -> &'a u8 {
        self
    }

    fn unwrap<U>(wrapped: &'a u8) -> &'a u8 {
        wrapped
    }
}

trait Lends<'a> {
    type Item: Wraps;

    fn lend(&self, byte: &'a u8) -> Self::Item;
    fn take(&self, item: Self::Item) -> &'a u8;
    fn lend_wrapped(&self, byte: &'a u8) -> <Self::Item as Wraps>::Wrapped<u8>;
    fn take_wrapped(&self, item: <Self::Item as Wraps>::Wrapped<u8>) -> &'a u8;
    fn itself(&self) -> &Self;
}

trait Refines<'a>: Lends<'a> {}

fn directly(lender: &dyn for<'a> Lends<'a>, short: &u8) -> &'static u8 {
    lender.take(lender.lend(short))
}

fn by_supertrait(lender: &dyn for<'a> Refines<'a>, short: &u8) -> &'static u8 {
    lender.take(lender.lend(short))
}

fn by_family(lender: &dyn for<'a> Lends<'a>, short: &u8) -> &'static u8 {
    let wrapped = lender.lend(short).wrap::<u8>();
    lender.take(Wraps::unwrap::<u8>(wrapped))
}

fn by_bound(lender: &dyn for<'a> Lends<'a, Item = &'a u8>, short: &u8) -> &'static u8 {
    lender.take_wrapped(lender.lend_wrapped(short))
}

fn by_hidden_type(lender: &dyn for<'a> Lends<'a>, short: &u8) -> &'static u8 {
    let hidden = lender.itself();
    hidden.take(hidden.lend(short))
}
