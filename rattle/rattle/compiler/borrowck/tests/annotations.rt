// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
struct Two<'a, 'b>(&'a u8, &'b u8);

impl<'a> Two<'a, 'a> { fn take(_x: &'a u8) {} }

struct Kept<T: 'static>(T);

fn bad_written_bound<T>() { let _p: Option<*const Kept<T>> = None; }
fn bad_no_value<'a, 'b>() { let _: &'a &'b u8; }
fn bad_assigned_later() { let (r,): (&'static u8,); let x = 1; r = &x; }

fn shorter<'a>(t: Two<'static, 'static>) -> &'a u8 { let Two::<'a, 'a>(r, _) = t; r }
fn bad_binding<'a>(t: Two<'static, 'static>) -> &'static u8 { let Two::<'a, 'a>(r, _) = t; r }

fn field_only_here<'a>(k: &'a u8) { let x = 1; let mut t = ((k,),); let _: (&'a u8,) = t.0; t = ((&x,),); }
fn bad_field() { let x = 1; let t = (Two(&x, &x),); let (Two::<'static, '_>(..),) = t; }
fn bad_element<'a>(k: &'a u8) { let x = 1; let mut a = [(k,)]; let _: (&'a u8,) = a[0]; a = [(&x,)]; }

fn bad_repeated_in_impl() { let x = 1; Two::<'static, '_>::take(&x); }

// A field keeps its `'static`, though its struct has no lifetime.
#[derive(Clone, Copy)] struct Callback { call: fn(&'static u8) -> &'static u8, byte: &'static u8 }
fn bad_call_of_a_field(c: Callback, x: &u8) -> &'static u8 { (c.call)(x) }
fn bad_write_to_a_field(mut c: Callback, x: &u8) -> Callback { c.byte = x; c }
fn annotated_field<'a>(c: Callback) { let _: &'a u8 = c.byte; }

#[derive(Clone, Copy)]
struct Tagged<T>(T, &'static u8);

fn tag<T>(it: &Tagged<T>) -> &'static u8 { it.1 }
fn bad_tag<T>(value: T, tag: &u8) -> Tagged<T> { Tagged(value, tag) }

fn bad_later_element(a: [&'static u8; 2], x: &u8) { let [_, mut b]: [&'static u8; 2] = a; b = x; }

// A type argument has to be well formed, though the signature doesn't mention its parameter.
fn nothing<T>() {}
fn inferred_argument() { nothing::<Kept<&u8>>() }
fn bounded_argument<'a, 'b: 'a>() { nothing::<&'a &'b u8>() }
fn bad_argument<'a, 'b>() { nothing::<&'a &'b u8>() }
fn bad_generic_argument<T>() { nothing::<Kept<T>>() }
fn bad_argument_of_a_pointer<'a>() -> fn() { nothing::<Kept<&'a u8>> }
