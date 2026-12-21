// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that are more or less general in their lifetimes than what meets them.

fn at_any<F: FnMut(&u8) + Unconditional + Drop>(mut visit: F) {
    visit(&1)
}

fn at_one<'a, F: FnOnce(&'a u8) + Unconditional>(item: &'a u8, visit: F) {
    visit(item)
}

pub fn twice<F: FnMut(&u8) + Unconditional + Drop>(item: u8, mut visit: F) {
    at_any(&mut visit);
    at_one(&item, visit)
}

pub fn a_closure(item: u8) {
    let visit = |_: &u8| ();
    at_one(&item, visit)
}

fn at_both<'a, F: FnOnce(&'a u8, &u8) + Unconditional>(item: &'a u8, visit: F) {
    visit(item, &1)
}

pub fn one_of_two<F: Fn(&u8, &u8) + Unconditional>(item: u8, visit: &F) {
    at_both(&item, visit)
}

fn forever<F: FnMut(&u8) + Unconditional + Drop + 'static>(visit: F) {
    at_any(visit)
}

pub fn outlasting<F: Fn(&u8) + Unconditional + Drop + 'static>(visit: F) {
    forever(visit)
}

pub trait Items {
    fn each<F: FnMut(&u8) + Unconditional + Drop>(&self, visit: F);
}

pub fn to_a_method<T: Items, F: FnMut(&u8) + Unconditional>(items: &T, visit: &mut F) {
    items.each(visit)
}

fn apply<A, R, F: FnOnce(A) -> R + Unconditional>(argument: A, function: F) -> R {
    function(argument)
}

pub fn lending<'a, F: Fn(&(u8, u8)) -> &u8 + Unconditional>(
    pair: &'a (u8, u8),
    pick: &F,
) -> &'a u8 {
    apply(pair, pick)
}

pub trait Sink<T: Drop> {
    fn put(&self, item: T);
}

impl<'a> Sink<&'a u8> for u8 {
    fn put(&self, _: &'a u8) {}
}

fn put_any<S: for<'a> Sink<&'a u8>>(sink: &S) {
    sink.put(&1)
}

/// The bound's `&'a u8: Drop` is for all `'a` too.
pub fn an_impl(sink: u8) {
    put_any(&sink)
}

pub struct Parser<'s>(&'s u8);

fn attempt<'s, F: FnMut(&mut Parser<'s>) + Unconditional + Drop>(
    parser: &mut Parser<'s>,
    mut rule: F,
) {
    rule(parser)
}

/// The bound also has one of the function's own lifetimes.
pub fn attempt_twice<'s, F: FnMut(&mut Parser<'s>) + Unconditional + Drop>(
    parser: &mut Parser<'s>,
    mut rule: F,
) {
    attempt(parser, &mut rule);
    attempt(parser, rule)
}

// A `dyn` or a pointer among a bound's arguments binds lifetimes of its own, and may have the bound's.

pub fn with_a_callback<F: FnOnce(&dyn Fn(&u8, &u8), &u8) + Unconditional>(
    callback: &dyn Fn(&u8, &u8),
    visit: F,
) {
    let item = 1;
    visit(callback, &item)
}

pub fn after_a_pointer<F: FnOnce(fn() -> &'static u8, &u8) + Unconditional>(
    pointer: fn() -> &'static u8,
    visit: F,
) {
    let item = 1;
    visit(pointer, &item)
}

pub trait Source<'a> {
    fn first(&self) -> &'a u8;
}

fn inside_a_dyn<F: FnOnce(&dyn Source<'_>) + Unconditional>(source: &dyn Source<'_>, visit: F) {
    visit(source)
}

pub fn met_by_a_pointer(source: &dyn Source<'_>, visit: fn(&dyn Source<'_>))
where
    fn(&dyn Source<'_>): Unconditional,
{
    inside_a_dyn(source, visit)
}

/// A bound's lifetime stays its own inside a method's function pointer.
pub trait Notifies<'t, T> {
    fn notify(&self, by_lifetime: fn(&'t u8), by_type: fn(T));
}

pub fn keep_notifier<N: for<'x> Notifies<'x, &'x u8>>(it: N) -> N {
    it
}

pub trait Pick<'a> {
    fn pick<X>(&self, item: &X);
}

pub fn calls_a_generic_method<T: for<'a> Pick<'a>>(it: &T) {
    it.pick(&1u8)
}
