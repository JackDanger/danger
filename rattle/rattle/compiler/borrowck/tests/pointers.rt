// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function may assume the bounds that its signature implies, so a pointer to it has to keep them.

#[derive(Clone, Copy)] struct Kept<T: 'static>(T);
#[derive(Clone, Copy)] struct Nested<'a, 'b>(&'a &'b ());

fn keep<'b>(_: Kept<&'b ()>, x: &'b u8) -> &'static u8 { x }

fn bound_static() -> for<'b> fn(Kept<&'b ()>, &'b u8) -> &'static u8 { keep }
fn bad_free_static<'b>() -> fn(Kept<&'static ()>, &'b u8) -> &'static u8 { keep }
fn bad_bound_static() -> for<'b, 'c> fn(Kept<&'c ()>, &'b u8) -> &'static u8 { keep }

trait Shortens<'b> { fn shorten<'a>(_: &'a [Self], x: &'b u8) -> &'a u8; }
impl<'b> Shortens<'b> for &'b () { fn shorten<'a>(_: &'a [Self], x: &'b u8) -> &'a u8 { x } }

type Shorten<'b, 'c> = for<'a> fn(&'a [&'c ()], &'b u8) -> &'a u8;

fn method<'b>() -> Shorten<'b, 'b> { Shortens::shorten }
fn bad_method<'b>() -> Shorten<'b, 'static> { Shortens::shorten }

// Nor may subtyping change them later.

fn bad_subtype<'b>(f: Shorten<'b, 'b>) -> Shorten<'b, 'static> { f }
fn bad_behind_a_reference<'b>(f: fn(&&'b ())) -> fn(&&'static ()) { f }

struct Field<'b>(for<'a> fn(Nested<'a, 'b>));

fn bad_in_a_field<'b>(f: Field<'b>) -> Field<'static> { f }

fn caller<'b, 'c>() -> fn(Shorten<'b, 'c>, &'b u8) -> &'c u8 { loop {} }
fn bad_in_a_parameter() -> u8 { let call = caller(); let r; { let x = 1; r = call(method(), &x); } *r }

// The function's own lifetimes may be shorter than the pointer's, if its bounds still hold.

fn first<'a>(all: &'a [&'a u8]) -> &'a u8 { all[0] }
fn has<'b>(_all: &[&'b u8], _one: &'b u8) {}

fn one_lifetime() -> for<'a> fn(&'a [&u8]) -> &'a u8 { first }
fn shorter_than_both() -> fn(&[&'static u8], &u8) { has }
fn two_free<'b>() -> fn(&[&'static u8], &'b u8) { has }
