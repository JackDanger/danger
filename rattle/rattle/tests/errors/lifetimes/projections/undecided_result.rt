// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function's name doesn't bind a lifetime that is only in its result, so its `Output` has just one.

trait Gives { type Out: Drop; }
impl<R: Drop, F: FnOnce(()) -> R> Gives for F { type Out = R; }

#[derive(Drop)]
struct Held<T: Gives>(T::Out);

fn hold<'a, T: Gives<Out = &'a u8> + Drop>(_: T, it: &'a u8) -> Held<T> { Held(it) }
fn forever<T: Gives<Out = &'static u8> + Drop>(held: Held<T>) -> &'static u8 { let Held(it) = held; it }

trait Lends { type Of<'a>: Drop; }
impl Lends for u8 { type Of<'a> = (); }

fn one<'a>(_: ()) -> &'a u8 { &1 }
fn lent<'a, T: Lends>(_: T::Of<'a>) -> &'a u8 { &1 }

fn by_name(it: &'static u8) -> &'static u8 { forever(hold(one, it)) }
fn bad_by_name(it: &u8) -> &'static u8 { forever(hold(one, it)) }
fn bad_by_a_family(it: &u8) -> &'static u8 { forever(hold(lent::<u8>, it)) }

// In a body too, a generic associated type needs its lifetimes, and decides none.

fn decided<T: Lends>() { let _: for<'z, 'a> fn(T::Of<'z>, &'a u8) -> T::Of<'a>; }
fn bad_parameter<T: Lends>() { let _: for<'a> fn(T::Of<'a>) -> &'a u8; }
fn bad_result<T: Lends>() { let _: for<'z, 'a> fn(&'z u8) -> T::Of<'a>; }
fn bad_binding<T: Lends>() { let _: &dyn for<'z, 'a> Maps<&'z u8, To = T::Of<'a>>; }

trait Maps<From> { type To; }

// Any other associated type there is taken at one lifetime, and not at the bound one.

impl<'a> Maps<u8> for &'a u8 { type To = &'a u8; }

fn any<T>() -> T { loop {} }
fn bad_projection(it: &u8) -> &'static u8 { forever(hold(any::<for<'a> fn(()) -> <&'a u8 as Maps<u8>>::To>(), it)) }
