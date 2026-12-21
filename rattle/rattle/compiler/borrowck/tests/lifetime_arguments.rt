// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A path may write the lifetimes that a function itself names.

fn take<'a, T>(_named: &'a T, _elided: &u8) {}

fn written<'a>(x: &'a u8) { let k = 1; take::<'a, u8>(x, &k); take::<'a>(x, &k); take::<'_, _>(&k, x) }
fn only_its_own_path() { let k = 1u8; take::<'static, u8>(&1, { take(&k, &k); &k }) }
fn bad_local<'a>(x: &'a u8) { let k = 1; take::<'a, u8>(&k, x) }
fn bad_pointer<'a>() -> fn(&'a u8, &u8) { take::<'static, u8> }

#[derive(Clone, Copy)]
struct Holder<'h>(&'h u8);

impl Holder<'_> { fn take<'a>(self, _x: &'a u8) {} }

fn after_an_impls<'a>(x: &'a u8) { let k = 1; Holder(&k).take::<'a>(x); Holder::take::<'a>(Holder(&k), x) }
fn bad_method<'a>(x: &'a u8) { let k = 1; Holder(x).take::<'a>(&k) }
fn bad_type<'a>(x: &'a u8) { let k = 1; Holder::<'a>::take::<'_>(Holder(&k), x) }

trait Takes<'t> { fn take<'a>(&self, of_trait: &'t u8, own: &'a u8); }

fn after_a_traits<'a, 't, T: Takes<'t>>(it: &T, t: &'t u8, x: &'a u8) { it.take::<'a>(t, x); T::take::<'a>(it, t, x) }
fn bad_traits<'a, 't, T: Takes<'t>>(it: &T, t: &'t u8) { it.take::<'a>(t, t) }

const ONE: u8 = 1;

fn bad_too_many<'a>(x: &'a u8) { take::<'a, 'a, u8>(x, x) }
fn bad_constant<'a>() -> u8 { ONE::<'a> }
