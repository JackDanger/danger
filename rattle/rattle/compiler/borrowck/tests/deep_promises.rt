// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait Lasting: 'static {}
fn lasts<T: 'static>() {}
fn beside<'a, T: 'a>(x: &'a u8, _: T) -> &'a u8 { x }

trait Wide: Copy + 'static { type A: Wide; type B: Wide; type C: Wide; type D: Wide; type E: Wide; type F: Wide; }
fn names_none<T: Wide>(x: T) -> T { x }

trait Deep { type Next: Deep; type Kept: Lasting; type Free; }
type Next<T> = <T as Deep>::Next;
type Far<T> = Next<Next<Next<Next<Next<Next<Next<Next<T>>>>>>>>;
fn far_down<T: Deep>() { lasts::<<Far<T> as Deep>::Kept>() }
fn bad_far_down<T: Deep>() { lasts::<<Far<T> as Deep>::Free>() }

trait A: 'static {} trait B: A {} trait C: B {} trait D: C {} trait E: D {} trait F: E {} trait G: F {} trait H: G {}
fn far_up<T: H>() { lasts::<T>() }
trait Above { type Part: H; }
fn far_up_from_a_part<T: Above>() { lasts::<T::Part>() }

fn needs<T: Deep>() where T::Kept: 'static {}
fn named_by_a_callee<T: Deep>() { needs::<Next<T>>() }
fn needs_more<T: Deep>() where T::Free: 'static {}
fn bad_named_by_a_callee<T: Deep>() { needs_more::<Next<T>>() }

trait At<'a> { type Item: 'a; fn at(x: &'a u8) -> Self::Item; }
trait Holds { type Lender: for<'a> At<'a>; }
fn under_a_binder<T: Holds>(x: &u8) -> &u8 { beside(x, T::Lender::at(x)) }
fn bad_under_a_binder<'b, T: Holds>(x: &'b u8, y: &u8) -> &'b u8 { beside(x, T::Lender::at(y)) }

trait Outlives<'a>: 'a {}
trait During<'a> { type Part: Outlives<'a>; }
trait Shorter<'a> {}
impl<'a, 'b, T: During<'b>> Shorter<'a> for (&'a &'b u8, T) where T::Part: 'a {}
fn for_shorter<'b, T>(_: &'b u8) where for<'a> (&'a &'b u8, T): Shorter<'a> {}
fn while_a_binder_ends<'b, T: During<'b>>(x: &'b u8) { for_shorter::<T>(x) }
trait Loose<'a> { type Part; }
impl<'a, 'b, T: Loose<'b>> Shorter<'a> for (&'a &'b u8, T, T) where T::Part: 'a {}
fn for_looser<'b, T>(_: &'b u8) where for<'a> (&'a &'b u8, T, T): Shorter<'a> {}
fn bad_while_a_binder_ends<'b, T: Loose<'b>>(x: &'b u8) { for_looser::<T>(x) }

impl<T: 'static> Lasting for T {}
trait Other { type Other; }
trait BadKept: Other { type Value: Lasting; }
trait Round { type Keeper: Other + BadKept<Value = <Self::Keeper as Other>::Other>; }
struct Borrows<'a, T>(&'a u8, T);
impl<'a, T> Other for Borrows<'a, T> { type Other = &'a u8; }
impl<'a, T: Round> BadKept for Borrows<'a, T> { type Value = <T::Keeper as Other>::Other; }
