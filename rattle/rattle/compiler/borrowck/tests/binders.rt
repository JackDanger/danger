// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Lend<'x> { fn lend(x: &'x u8) -> &'static u8; }
impl Lend<'static> for u8 { fn lend(x: &'static u8) -> &'static u8 { x } }

// An impl has to meet its trait's `for<..>` bounds at every lifetime.

trait Maps<T>: Fn(&T) -> &T {}
impl<T> Maps<T> for fn(&T) -> &T {}

trait BadSupertrait: for<'x> Lend<'x> {}
impl BadSupertrait for u8 {}

trait Makes<'a> { type With: Fn() -> &'a u8; }
impl<'a> Makes<'a> for u8 { type With = fn() -> &'a u8; }

trait BadAssociated { type With: Fn(&u8) -> u8; }
impl BadAssociated for u8 { type With = fn(&'static u8) -> u8; }

// A supertrait's `for<..>` holds only where its types are well formed.

trait Implies<'a>: for<'x> Fn(&'a u8, &'x ()) -> (&'x u8, Option<&'x &'a ()>) {}

fn first<'a, 'b, X: Copy, F: Fn(&'a u8, &'b ()) -> (&'b u8, X)>(f: &F, r: &'a u8, u: &'b ()) -> &'b u8 { f(r, u).0 }
fn shorter<'a, F: Implies<'a>>(f: &F, r: &'a u8, u: &'a ()) -> &'a u8 { first(f, r, u) }
fn bad_longer<'a, F: Implies<'a>>(f: &F, r: &'a u8, u: &'static ()) -> &'static u8 { first(f, r, u) }

// That holds too if it passes on a bound of its own. Its users then needn't show the bound twice.

struct Calls<F>(F);
trait Base { type Item; }
trait Derived: Base {}
trait BadDerived: Base {}
impl<F: Fn(&u8)> Base for Calls<F> { type Item = u8; }
impl<F: Fn(&u8)> Derived for Calls<F> {}
impl<F: Fn(&'static u8)> BadDerived for Calls<F> {}

fn takes_derived<T: Derived<Item = u8>>(_: &T) {}
fn passes_derived<F: Fn(&u8)>(calls: &Calls<F>) { takes_derived(calls) }

// A trait's lifetime arguments are under its own `for<..>`, and not under one around it.

fn inside_a_pointer(f: fn(&'static dyn for<'x> Takes<'x>), it: &'static dyn for<'x> Takes<'x>) { f(it) }
fn inside_another_for(f: fn(&dyn for<'x> Takes<'x>), it: &dyn for<'x> Takes<'x>) { f(it) }
fn inside_a_witness<'a>(it: &'a dyn for<'x> Takes<'x>) -> &'a dyn for<'x> Takes<'x> { it.clone() }
fn bad_for_one_lifetime<'a>(f: fn(&dyn for<'x> Takes<'x>), it: &'a dyn Takes<'a>) { f(it) }

trait Takes<'x> { fn take(&self, x: &'x u8); }

// `&'r T::Of<'a>` implies that the associated type outlives `'r`, but not that `'a` does.

trait Family { type Of<'a>; }

fn visit<T: Family>(_: &impl Fn(&mut T::Of<'_>)) {}
fn passes_visitor<T: Family>(f: &impl Fn(&mut T::Of<'_>)) { visit::<T>(f) }
fn makes_visitor<T: Family>() { visit::<T>(&|_| ()) }

fn shorten<T: Family>(_: &impl for<'r, 'a> Fn(&'r T::Of<'a>, &'a u8) -> &'r u8) {}
fn bad_argument_outlives<T: Family>() { shorten::<T>(&|_, x| x) }

// Nor does a `for<..>` inside that one learn it.

trait Lasts<'r> {}
impl<'r, T: 'r> Lasts<'r> for T {}

trait Orders<'short, 'long, Implied> {}
impl<'short, 'long: 'short, Implied> Orders<'short, 'long, Implied> for u8 {}

trait Below<'r, 'a, Implied> {}
trait Above<'r, 'a, Implied> {}
impl<'r, 'a, T: Family, O> Below<'r, 'a, &'r T::Of<'a>> for (T, O) where T::Of<'a>: Lasts<'r>, O: for<'p> Orders<'p, 'a, &'p &'r ()> {}
impl<'r, 'a, T: Family, O> Above<'r, 'a, &'r T::Of<'a>> for (T, O) where T::Of<'a>: Lasts<'r>, O: for<'p> Orders<'r, 'p, &'a &'p ()> {}

fn bad_below<'a, T: Family>(it: &(T, u8)) { let _: &dyn for<'r> Below<'r, 'a, &'r T::Of<'a>> = it; }
fn bad_above<T: Family>(it: &(T, u8)) { let _: &dyn for<'r, 'a> Above<'r, 'a, &'r T::Of<'a>> = it; }

// The type itself outlives whatever a reference to it does.

trait Sees<Implied> {}
impl<'p, 'x, U> Sees<&'p &'x ()> for &'x U {}

fn sees<'x>(_: &impl for<'p> Sees<&'p &'x ()>) {}
fn behind_a_reference<T: Family>(it: T::Of<'_>) -> T::Of<'_> { sees(&&it); it }

// What an impl needs doesn't become an assumption, though it makes an inferred lifetime equal to another.

trait Same { type As; }
impl<T> Same for T { type As = T; }

trait Inferred<'r, 'a, Implied> { type Out: 'a; }
impl<'x: 'a, 'r, 'a, Implied, T> Inferred<'r, 'a, Implied> for T where &'x (): Lasts<'r>, T: Same<As = &'x u8> { type Out = &'x (); }

trait Reversed<'r, 'a, First, Second> {}
impl<'r: 'a, 'a> Reversed<'r, 'a, &'r &'a (), &'a &'a ()> for u8 {}

fn reverse<L: 'static, V>()
where
    for<'r, 'a> &'a L: Inferred<'r, 'a, &'r &'a ()>,
    V: for<'r, 'a> Reversed<'r, 'a, &'r &'a (), &'a <&'a L as Inferred<'r, 'a, &'r &'a ()>>::Out>,
{}
fn bad_reversed() { reverse::<u8, u8>() }
