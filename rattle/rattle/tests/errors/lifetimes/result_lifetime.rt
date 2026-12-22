// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// This would give one impl of `Fn` a different `Output` for each lifetime.

fn call<F: for<'a> Fn() -> &'a u8>(function: &F) {}

// It is the resolved types that count, at any depth.

type Ignore<'a> = ();

fn bad_dropped_by_an_alias(_: for<'a> fn(Ignore<'a>) -> &'a u8) {}
fn bad_in_another_signature(_: for<'a> fn() -> fn(&'a u8)) {}

fn dropped_from_the_result(_: for<'a> fn() -> Ignore<'a>) {}
fn decided_in_another_signature(_: for<'a> fn(fn() -> &'a u8) -> &'a u8) {}

// The impl that a type holds for its own `for<..>` bound neither decides a lifetime nor needs one.

trait Lends<'x> { type Out; }
impl<'x> Lends<'x> for u8 { type Out = (); }
struct Held<T: for<'x> Lends<'x>>(T);

fn bad_by_a_held_impl(_: for<'a> fn(Held<u8>) -> &'a u8) {}
fn bad_in_a_bound<F: for<'a> Fn(Held<u8>) -> &'a u8>(_: &F) {}
fn held_in_the_result(_: fn() -> Held<u8>) {}
