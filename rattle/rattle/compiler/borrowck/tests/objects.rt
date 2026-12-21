// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Get { fn get(&self) -> &u8; fn set(&mut self) {} }

impl Get for u8 { fn get(&self) -> &u8 { self } }
impl Get for &u8 { fn get(&self) -> &u8 { *self } }

fn lent(x: &u8) -> &u8 { let d: &dyn Get = x; d.get() }
fn bad_lent(_k: &u8) -> &u8 { let x = 1u8; let d: &dyn Get = &x; d.get() }
fn bad_changed_while_lent(d: &mut dyn Get) -> u8 { let r = d.get(); d.set(); *r }

fn boxed<'a>(x: &'a u8) -> Box<dyn Get + Drop + 'a> { Box::new(x) }
fn bad_boxed(x: &u8) -> Box<dyn Get + Drop> { Box::new(x) }
fn bad_boxed_generic<T: Get + Drop>(x: T) -> Box<dyn Get + Drop> { Box::new(x) }
fn bad_box_moved_while_lent(b: Box<dyn Get + Drop>) -> u8 { let r = b.get(); drop(b); *r }

fn first(s: &[u8]) -> &u8 { &s[0] }
fn fill(_s: &mut [u8], _with: u8) {}
fn slice_in_two_phases(s: &mut [u8]) { fill(s, s[0]); fill(s, 1); }
fn bad_slice_changed(s: &mut [u8]) -> u8 { let r = first(s); fill(s, 1); *r }
fn bad_slice_reborrowed(mut s: &mut [u8]) -> u8 { let r = &s[0]; s = &mut *s; s[1] = 1; *r }
fn bad_slice_from_two_arms(c: bool, s: &mut [u8], t: &mut [u8]) -> u8 { let r = &s[0]; fill(if c { s } else { t }, 1); *r }
fn bad_slice_in_a_field(w: (&mut [u8],)) -> u8 { let r = &w.0[0]; w.0[1] = 2; *r }

async fn wait() {}
async fn held_across_await() -> u8 { let mut x = 1; let r = &mut x; wait().await; *r = 2; x }
async fn keep(x: &u8) -> &u8 { wait().await; x }
async fn bad_awaited_local(_k: &u8) -> &u8 { let x = 1; keep(&x).await }
async fn bad_changed_while_pending() -> u8 { let mut x = 1; let f = keep(&x); x = 2; *f.await }

fn calls_through_unique(f: &mut dyn FnMut(u8)) { f(1) }
fn bad_calls_through_shared(f: &dyn FnMut(u8)) { f(1) }
fn bad_consumes_through_shared(f: &dyn FnOnce(u8)) { f(1) }
fn bad_consumes_through_unique(f: &mut dyn FnOnce(u8)) { f(1) }

// A table's impl has to be for the hidden type's own `for<..>`.

trait Once {}
trait Always {}
impl Once for fn(&'static u8) {}
impl Always for fn(&u8) {}

fn unused_binder(f: &for<'a, 'b> fn(&'a u8)) -> &dyn Always { f }
fn bad_impl_for_one_lifetime(f: &mut fn(&u8)) -> &mut dyn Once { f }
fn bad_impl_for_every_lifetime<'a>(f: &'a mut fn(&'static u8)) -> &'a mut dyn Always { f }
fn bad_bound_for_one_lifetime<T: 'static>(f: &mut fn(&T)) -> &mut dyn Once where fn(&'static T): Once { f }
