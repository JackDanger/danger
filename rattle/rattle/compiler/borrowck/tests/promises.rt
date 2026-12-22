// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait Lasting: 'static { fn new() -> Self; }
trait Extends: Lasting {}
trait Has { type Plain: 'static; type Bounded: Extends; type Free; }
fn lasts<T: 'static>() {}

fn calls<T: Lasting>() -> T { T::new() }
fn by_supertrait<T: Extends>() { lasts::<T>() }
fn by_parts<T: Has>() { lasts::<T::Plain>(); lasts::<T::Bounded>() }
fn bad_other_part<T: Has>() { lasts::<T::Free>() }
fn bad_whole<T: Has>() { lasts::<T>() }
fn bad_other_parameter<T: Lasting, U>() { lasts::<U>() }

trait For<'a>: 'a {}
fn at_its_lifetime<'a, T: For<'a>>() { let _: Option<&'a T> = None; }
fn bad_at_another<'a, T: For<'a>>() { lasts::<T>() }

impl<T: Lasting> Lasting for (T,) { fn new() -> Self { (T::new(),) } }
trait Chain: 'static { type Next: Chain; }
fn ends<T: Chain>() { lasts::<<T::Next as Chain>::Next>() }

trait Circle: 'static {}
trait BadAround: Circle {}
impl<T> BadAround for (T,) {}
impl<T> Circle for (T,) where (T,): BadAround {}

trait BadOwnType: 'static {}
trait Leads { type To: BadOwnType; }
impl<T: Leads<To = (T,)>> BadOwnType for (T,) {}

trait Store: 'static { type Part: 'static; }
impl<T: Extends + Has> Store for Option<T> { type Part = T::Bounded; }
trait BadStore { type Part: 'static; }
impl<T: Has> BadStore for Option<T> { type Part = T::Free; }
trait Lend { type Item<'a>; }
impl<T: Extends> Lend for Option<T> { type Item<'a> = &'a T; }

trait At<'a> { type Item: 'a; fn at(x: &'a u8) -> Self::Item; }
fn beside<'a, T: 'a>(x: &'a u8, _: T) -> &'a u8 { x }
fn under_a_binder<T: for<'a> At<'a>>(x: &u8) -> &u8 { beside(x, T::at(x)) }
fn bad_under_a_binder<'b, T: for<'a> At<'a>>(x: &'b u8, y: &u8) -> &'b u8 { beside(x, T::at(y)) }

trait Owned: 'static {}
impl Owned for u8 {}
impl Owned for &'static u8 {}
fn keep<T: 'static>(_: T) {}
fn copied(x: &u8) -> impl Owned { *x }
fn keeps_a_result(x: &u8) { keep(copied(x)) }
fn bad_result(x: &u8) -> impl Owned { x }

struct Kept<T: 'static>(T);
struct Lent<'a, 'b>(&'a &'b u8);
fn by_value<T>(_: Kept<T>) {}
fn by_reference<T>(_: &Kept<T>) { lasts::<T>() }
fn of_a_lifetime(it: &Kept<&u8>) -> &'static u8 { it.0 }
impl<T: Clone> Clone for Kept<T> { fn clone(&self) -> Self { Kept(self.0.clone()) } }
trait Maybe { fn take<T>(_: Option<Kept<T>>) { lasts::<T>() } }
fn bad_with_no_value<T, M: Maybe>() { M::take::<T>(None) }
impl<'a, 'b> Lent<'a, 'b> { fn shorten(x: &'b u8) -> &'a u8 { x } }
fn bad_with_no_self(x: &u8) -> &'static u8 { Lent::shorten(x) }

// A bound on a generic associated type isn't a `where` clause.
trait Picks { type Of<'a>: 'a; fn pick<'x, F: for<'a> Fn(Self::Of<'a>, &'a u8) -> &'a u8>(x: &'x u8, f: F) -> &'x u8; }
impl<T> Picks for Option<T> { type Of<'a> = &'a u8; fn pick<'x, F: for<'a> Fn(Self::Of<'a>, &'a u8) -> &'a u8>(x: &'x u8, f: F) -> &'x u8 { f(x, x) } }
