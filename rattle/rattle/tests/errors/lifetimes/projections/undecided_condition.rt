// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl's condition at a lifetime that the header doesn't decide isn't met by a bound at another.

trait Gives { type Out; }
trait Parses<'s> { type Out; }

struct Held<T: Gives>(T::Out);

impl<'s, P: Parses<'s>> Gives for (&'s u8, &'s u8, P) { type Out = P::Out; }

fn bad_held<'c, P: Parses<'static>>(x: Held<(&'c u8, &'static u8, P)>) -> P::Out { let Held(it) = x; it }

// Nor does a type parameter stand for one type at two lifetimes.

impl<T> Gives for (T, T) { type Out = T; }

fn same<'c>(x: &'c u8) -> <(&'c u8, &'c u8) as Gives>::Out { x }
fn bad_two<'c>(x: <(&'static u8, &'c u8) as Gives>::Out) -> &'static u8 { x }
