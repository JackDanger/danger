// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic function is called at an associated type that takes types, so that type needs a token.

trait Wrapping {
    type Of<T>;

    type Both<A, B>;
}

fn same<T>(it: T) -> T {
    it
}

fn at_a_borrow<'a, W: Wrapping>(it: W::Of<&'a u8>) -> W::Of<&'a u8> {
    same(it)
}

fn inside<W: Wrapping, T>(it: Option<W::Both<T, W::Of<u8>>>) -> Option<W::Both<T, W::Of<u8>>> {
    same(it)
}

fn lent<T>(it: &T) -> &T {
    it
}

fn lends_one<'a, W: Wrapping>(it: Option<W::Of<&'a u8>>) -> Option<W::Of<&'a u8>> {
    lent(&it);
    it
}

struct Plain;

impl Wrapping for Plain {
    type Of<T> = T;

    type Both<A, B> = (A, B);
}

fn by_a_plain_impl(it: &u8) -> &u8 {
    at_a_borrow::<Plain>(it)
}

/// Its types hold more than their arguments.
struct Tagged<Tag>(Tag);

impl<Tag> Wrapping for Tagged<Tag> {
    type Of<T> = (Tag, Option<T>);

    type Both<A, B> = u8;
}

fn by_a_generic_impl<'a, Tag>(it: (Tag, Option<&'a u8>)) -> (Tag, Option<&'a u8>) {
    at_a_borrow::<Tagged<Tag>>(it)
}

fn by_a_borrowing_impl<'a, 'b>(it: (&'b bool, Option<&'a u8>)) -> (&'b bool, Option<&'a u8>) {
    at_a_borrow::<Tagged<&'b bool>>(it)
}

trait Lend {
    type Item<'a>;
}

struct Holding<'a, L: Lend>(L::Item<'a>);

fn in_a_field<'a, L: Lend>(it: Holding<'a, L>) -> Holding<'a, L> {
    same(it)
}

fn in_a_field_for_ever<L: Lend>(it: Holding<'static, L>) -> Holding<'static, L> {
    same(it)
}

trait Gives {
    type Item;
}

impl<T> Gives for fn() -> T {
    type Item = T;
}

struct Given<G: Gives>(G::Item);

fn only_in_a_field<'a, T>(it: Given<fn() -> (&'a u8, T)>) -> Given<fn() -> (&'a u8, T)> {
    same(it)
}

fn fixed_by_a_bound<'a, G: Gives<Item = &'a u8>>(it: Given<G>) -> Given<G> {
    same(it)
}

fn under_a_lone_borrow<'a, L: Lend>(it: &Option<L::Item<'a>>) {
    let _kept = lent(it);
}

impl Lend for Plain {
    type Item<'a> = (&'a u8, u8);
}

fn hold<'a, L: Lend + 'a>(it: L::Item<'a>) -> impl FnOnce() -> L::Item<'a> {
    move || it
}

/// Only the impl's definition shows where the closure's lifetime is.
fn held_briefly(n: u8) -> u8 {
    *hold::<Plain>((&n, 1))().0
}

pub trait Copies {
    type At<'a>: Clone + Drop
    where
        Self: 'a;
}

/// The derive asks for the bound that the trait declares already.
#[derive(Clone, Drop)]
pub struct Held<'a, T: Copies + 'a>(pub T::At<'a>);
