// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound holds while its types live.

use crate::Named;

fn name_of<T: Named>(it: &T) -> &u8 {
    it.name()
}

pub trait Picks<U> {
    fn pick<'r>(&self, from: &'r U) -> &'r u8;
}

pub struct First;

impl<U: Named> Picks<U> for First {
    fn pick<'r>(&self, from: &'r U) -> &'r u8 {
        name_of(from)
    }
}

fn through<'r, U, P: Picks<U>>(picker: &P, from: &'r U) -> &'r u8 {
    picker.pick(from)
}

pub fn by_another_parameter<'r, U: Named>(first: &First, from: &'r U) -> &'r u8 {
    through(first, from)
}

fn project<T, F: FnOnce(&T) -> &u8 + Unconditional>(it: &T, f: F) -> &u8 {
    f(it)
}

pub fn by_a_closure<T: Named>(it: &T) -> &u8 {
    project(it, |x| name_of(x))
}

pub trait Counted {
    fn count(&self) -> u8;
}

fn itself<T: Counted>(it: &T) -> &T {
    it
}

/// Its `T` has no lifetime, so it picks its own call's.
pub fn by_the_call<T: Counted>(it: &T) -> u8 {
    itself(it).count()
}

pub trait Lender {
    type Item<'a>: Counted + Drop
    where
        Self: 'a;

    fn lend<'a>(&'a self) -> Self::Item<'a>;
}

pub fn of_a_lent_item<L: Lender>(lender: &L) -> u8 {
    let item = lender.lend();
    itself(&item).count()
}

pub trait Keyed {
    fn get<Q: Copy>(&self, key: Q) -> &u8;
}

pub struct Pair<'a, T>(&'a u8, T);

impl<T: Named> Keyed for Pair<'_, T> {
    fn get<Q: Copy>(&self, _key: Q) -> &u8 {
        self.1.name()
    }
}

fn at_zero<K: Keyed>(it: &K) -> &u8 {
    it.get(0u8)
}

pub fn by_a_generic_method<'r, T: Named>(pair: &'r Pair<'_, T>) -> &'r u8 {
    at_zero(pair)
}

pub trait Source<T> {
    fn source(&self) -> &T;
}

pub fn erased<'a, T: 'a, S: Source<T> + Sync + 'a>(it: &'a S) -> &'a (dyn Source<T> + 'a) {
    it
}

pub trait Sink {
    fn put(&mut self, byte: u8);
    fn last(&mut self) -> &mut u8;
}

pub struct Writer<'a, W>(&'a mut W);

impl<'a, W: Sink> Writer<'a, W> {
    fn write(&mut self, byte: u8) -> &mut Writer<'a, W> {
        self.0.put(byte);
        self
    }
}

pub trait Shown {
    fn show<W: Sink>(&self, to: &mut Writer<'_, W>);
}

impl Shown for u8 {
    fn show<W: Sink>(&self, to: &mut Writer<'_, W>) {
        to.write(*self).write(0);
    }
}

impl<T: Shown> Shown for Pair<'_, T> {
    fn show<W: Sink>(&self, to: &mut Writer<'_, W>) {
        self.0.show(to);
        self.1.show(to);
    }
}

fn show_to<T: Shown, W: Sink>(it: &T, sink: &mut W) {
    let mut writer = Writer(sink);
    it.show(&mut writer);
    let Writer(_sink) = writer;
}

pub fn by_its_own_parameter<W: Sink>(pair: &Pair<'_, u8>, sink: &mut W) {
    show_to(pair, sink)
}

fn beside<'r, U, P: Picks<U>>(picker: &'r P, from: &'r U) -> (&'r P, &'r u8) {
    (picker, picker.pick(from))
}

// Writing both bounds doesn't shorten `P`'s to `'a`.
fn both_written<'a, U: 'a, P: Picks<U> + 'a>(picker: &'a P, from: &'a U) -> (&'a P, &'a u8) {
    beside(picker, from)
}

fn one_implied<'a, U, P: Picks<U> + 'a>(picker: &'a P, from: &'a U) -> (&'a P, &'a u8) {
    both_written(picker, from)
}

pub struct Spot<'a>(&'a str);

/// Its parameter's type implies that the text is `'static`.
pub fn name_forever(spot: &'static Spot<'_>) -> &'static str {
    spot.0
}

pub fn name_again(spot: &'static Spot<'static>) -> &'static str {
    name_forever(spot)
}
