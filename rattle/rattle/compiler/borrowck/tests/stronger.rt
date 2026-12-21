// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A capture that has to outlive a lifetime which the closure binds has to be `'static`.

fn apply(_: impl FnMut(&u8) -> &u8) {}

fn returns_a_capture(zero: &'static u8) { apply(|x| if *x == 0 { zero } else { x }) }
fn stores_a_capture() { let one = &1; let _set = |out: &mut &u8| *out = one; }
fn nested(zero: &'static u8) { (|| apply(|_| zero))() }
fn pointer() -> for<'r> fn(&'r u8, &'static u8) -> &'r u8 { |_, x| x }

fn bad_local() { let x = 1; apply(|_| &x) }
fn bad_parameter(x: &u8) { apply(|_| x) }
fn bad_outer_parameter() { (|x: &u8| apply(|_| x))(&1) }
fn bad_replaced_capture() { let (x, mut next) = (1, &0); apply(|_| std::mem::replace(&mut next, &x)) }
fn bad_pointer<'x>() -> for<'r> fn(&'r u8, &'x u8) -> &'r u8 { |_, x| x }

// An associated type is bounded through a lifetime that it outlives, or else through its arguments.

trait Show {}
trait Graph<T> { type Node: Show; fn first(&self) -> &Self::Node; fn make(&self) -> Self::Node; }
type Shown<'a> = Box<dyn Show + 'a>;

fn by_arguments<G: Graph<u8>>(g: &G) -> &dyn Show { (|| g.first() as &dyn Show)() }
fn by_clause<'a, G: Graph<u8>>(g: G, out: &mut Shown<'a>) where G::Node: 'a { (|| *out = Box::new(g.make()))() }
fn by_parameter<G: Graph<u8>>(node: Option<&G::Node>) -> Option<&dyn Show> { node.map(|it| it as &dyn Show) }
fn beside_another_bound<'u, 'a, G: Graph<u8> + 'u>(g: &'a G) -> &'a dyn Show { (|| g.first() as &dyn Show)() }

fn bad_unbounded<'a, G: Graph<u8>>(g: G, out: &mut Shown<'a>) { (|| *out = Box::new(g.make()))() }
fn bad_argument<'a, T, G: Graph<T> + 'a>(g: G, out: &mut Shown<'a>) { (|| *out = Box::new(g.make()))() }
fn bad_clause<'a, 'b, G: Graph<u8>>(g: G, out: &mut Shown<'a>) where G::Node: 'b { (|| *out = Box::new(g.make()))() }

// A bound that only the strict rules need doesn't limit a returned type's lifetimes.

impl Show for &u8 {}
fn ignore<'a, T>(x: &'a u8, _: T) -> impl Show + 'a { x }
fn returned<'a, I: Iterator>(x: &'a u8, all: I) -> impl Iterator<Item = Shown<'a>> { all.map(move |it| Box::new(ignore(x, it)) as Shown) }

// Nothing makes an unreachable closure, but its body is checked.

fn unreachable(a: Option<&u8>, b: &u8) -> u8 { return 0; *a.unwrap_or_else(|| (|| b)()) }
fn bad_unreachable() { return; let _get = || { let x = 1; &x }; }
