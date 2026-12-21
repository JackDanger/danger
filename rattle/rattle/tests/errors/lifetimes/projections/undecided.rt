// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A header reads each lifetime of an impl off its own types and bounds, and never guesses one.

trait Gives { type Out; }
trait Lends { type Item<'x>; }

struct Calls<F>(F);
struct Borrows<L>(L);

impl<'a, F: Fn(&u8) -> &'a u8> Gives for Calls<F> { type Out = &'a u8; }
impl<'a, L: for<'x> Lends<Item<'x> = &'a u8>> Gives for Borrows<L> { type Out = &'a u8; }
impl<'a> Gives for (&'a u8, &'a u8) { type Out = &'a u8; }

fn under_a_binder<'c, F: Fn(&u8) -> &'c u8>(x: &'c u8) -> <Calls<F> as Gives>::Out { x }
fn bad_under_a_binder<'c, F: Fn(&u8) -> &'c u8>(x: <Calls<F> as Gives>::Out) -> &'static u8 { x }
fn bad_bound_there<F: Fn(&u8) -> &u8>(x: <Calls<F> as Gives>::Out) -> &'static u8 { x }

fn by_a_family<'c, L: for<'x> Lends<Item<'x> = &'c u8>>(x: &'c u8) -> <Borrows<L> as Gives>::Out { x }
fn bad_by_a_family<'c, L: for<'x> Lends<Item<'x> = &'c u8>>(x: <Borrows<L> as Gives>::Out) -> &'static u8 { x }

fn twice<'c>(x: &'c u8) -> <(&'c u8, &'c u8) as Gives>::Out { x }
fn bad_twice<'c>(x: <(&'c u8, &'static u8) as Gives>::Out) -> &'static u8 { x }
fn bad_twice_in_a_clause<'c>() where <(&'c u8, &'static u8) as Gives>::Out: 'static {}

// A condition waits for a lifetime that a later one gives.

trait Parses<'s> { type Out; }
struct Parsed<P, I>(P, I);

impl<'s> Parses<'s> for u8 { type Out = &'s u8; }
impl<'s, P: Parses<'s>, I: Iterator<Item = &'s u8>> Gives for Parsed<P, I> { type Out = P::Out; }

fn given_later<'c, I: Iterator<Item = &'c u8>>(x: &'c u8) -> <Parsed<u8, I> as Gives>::Out { x }
