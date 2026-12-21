// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What is assumed of a generic associated type, and what a call through its `for<..>` has to show.

trait Pick {
    type Out<'y>;
}

impl Pick for u8 {
    type Out<'y> = u8;
}

impl Pick for u16 {
    type Out<'y> = &'y u8;
}

impl<U: Pick> Pick for Option<U> {
    type Out<'y> = U::Out<'y>;
}

trait Picks {
    type Of<U: Pick>;
}

fn lasts<A: 'static>(_it: &A) {}

pub fn bad_other_type<T: Picks>(it: &T::Of<u16>)
where
    T::Of<u8>: 'static,
{
    lasts(it)
}

pub fn bad_other_inner_type<T: Picks>(it: &T::Of<Option<u16>>)
where
    T::Of<Option<u8>>: 'static,
{
    lasts(it)
}

pub fn same_type<T: Picks>(it: &T::Of<Option<u16>>)
where
    T::Of<Option<u16>>: 'static,
{
    lasts(it)
}

pub fn same_parameter<T: Picks, U: Pick>(it: &T::Of<Option<U>>)
where
    T::Of<Option<U>>: 'static,
{
    lasts(it)
}

pub fn passed_on<T: Picks, U: Pick>(it: &T::Of<Option<U>>)
where
    T::Of<Option<U>>: 'static,
{
    same_parameter::<T, U>(it)
}

trait Lends {
    type Item<'a>
    where
        Self: 'a;
}

pub trait Keeps<'a, T, W> {
    fn keep(&self, it: T) -> &'a u8;
}

static ZERO: u8 = 0;

pub fn bad_object<T: Lends>(it: T, by: &dyn for<'a> Keeps<'a, T, T::Item<'a>>) -> &'static u8 {
    by.keep(it)
}

pub fn bad_pointer<T: Lends>(
    it: T,
    by: for<'a> fn(&'a u8, Option<T::Item<'a>>, T) -> &'a u8,
) -> &'static u8 {
    by(&ZERO, None, it)
}

pub fn bad_callback<T: Lends>(
    it: T,
    by: &dyn for<'a> Fn(&'a u8, Option<T::Item<'a>>, T) -> &'a u8,
) -> &'static u8 {
    by(&ZERO, None, it)
}

pub fn object<'r, T: Lends + 'r>(it: T, by: &dyn for<'a> Keeps<'a, T, T::Item<'a>>) -> &'r u8 {
    by.keep(it)
}

pub fn pointer<T: Lends>(it: T, by: for<'a> fn(&'a u8, Option<T::Item<'a>>, T) -> &'a u8) -> u8 {
    *by(&ZERO, None, it)
}

// A bound at one instance serves that instance, and no other.

trait AtByte
where
    Self::Of<u8>: 'static,
{
    type Of<U>;
}

pub fn at_that_type<T: AtByte>(it: &T::Of<u8>) {
    lasts(it)
}

pub fn bad_at_other_type<T: AtByte>(it: &T::Of<&u8>) {
    lasts(it)
}

trait AtStatic
where
    Self::Of<'static>: 'static,
{
    type Of<'a>;
}

pub fn at_that_lifetime<T: AtStatic>(it: &T::Of<'static>) {
    lasts(it)
}

pub fn bad_at_other_lifetime<T: AtStatic>(it: &T::Of<'_>) {
    lasts(it)
}

trait Two {
    type Of<U, V>;
    type By<U: Pick>;
}

impl<U, V> Pick for (U, V) {
    type Out<'y> = U;
}

pub fn bad_swapped_types<'a, T: Two>(it: &T::Of<&'a u8, u8>)
where
    T::Of<u8, &'a u8>: 'static,
{
    lasts(it)
}

pub fn bad_swapped_in_impl<'a, T: Two>(it: &T::By<(&'a u8, u8)>)
where
    T::By<(u8, &'a u8)>: 'static,
{
    lasts(it)
}
