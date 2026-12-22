// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait Shape: Clone { fn sides(&self) -> u8; }
#[derive(Clone)]
struct Lent<'a>(&'a u8);
impl Shape for Lent<'_> { fn sides(&self) -> u8 { *self.0 } }

trait Holds<'a>: Clone {
    fn get(&self) -> &'a u8;
    fn set(&mut self, it: &'a u8);
    fn with(&self, it: &'a u8) -> Self;
    fn me(&mut self) -> &mut Self;
}
impl<'a> Holds<'a> for Lent<'a> {
    fn get(&self) -> &'a u8 { self.0 }
    fn set(&mut self, it: &'a u8) { self.0 = it; }
    fn with(&self, it: &'a u8) -> Self { Lent(it) }
    fn me(&mut self) -> &mut Self { self }
}

trait Any {}
impl<T> Any for T {}

fn boxed<'a>(d: &(dyn Shape + 'a)) -> Box<dyn Shape + 'a> { Box::new(d.clone()) }
fn boxed_for_good(d: &(dyn Shape + 'static)) -> Box<dyn Shape> { Box::new(d.clone()) }
fn bad_boxed_for_good(d: &dyn Shape) -> Box<dyn Shape> { Box::new(d.clone()) }
fn boxed_in_closure<'a>(d: &(dyn Shape + 'a)) -> Box<dyn Any + 'a> { let c = d.clone(); (move || -> Box<dyn Any + 'a> { Box::new(c) })() }
fn bad_boxed_in_closure(d: &dyn Shape) -> Box<dyn Any> { let c = d.clone(); (move || -> Box<dyn Any> { Box::new(c) })() }
fn bad_opened_in_closure(d: &dyn Shape) -> Box<dyn Any> { (|| -> Box<dyn Any> { Box::new(d.clone()) })() }

fn outlasts_the_box() -> u8 { let x = 1; let b: Box<dyn Shape + '_> = Box::new(Lent(&x)); let c = (&*b).clone(); drop(b); c.sides() }
fn changed_afterward() -> u8 { let mut x = 1; let d: &dyn Shape = &Lent(&x); let n = d.clone().sides(); x = 2; n + x }
fn changed_once_moved() -> u8 { let mut x = 1; let d: &dyn Shape = &Lent(&x); let c = d.clone(); drop(c); x = 2; x }
fn bad_changed() -> u8 { let mut x = 1; let d: &dyn Shape = &Lent(&x); let c = d.clone(); x = 2; c.sides() }
fn bad_changed_before_drop() { let mut x = 1; let d: &dyn Shape = &Lent(&x); let _c = d.clone(); x = 2; }
fn bad_changed_in_list() { let mut x = 1; let d: &dyn Shape = &Lent(&x); let c = d.clone(); let all = vec![c]; x = 2; drop(all); }
fn bad_changed_in_closure() -> u8 { let mut x = 1; let d: &dyn Shape = &Lent(&x); let c = d.clone(); let f = move || c.sides(); x = 2; f() }
fn bad_dangles() { let _b: Box<dyn Any + '_>; let x = 1; let d: &dyn Shape = &Lent(&x); _b = Box::new(d.clone()); }
fn returns_early(stop: bool) -> u8 { let x = 1; let d: &dyn Shape = &Lent(&x); let c = d.clone(); if stop { return 0; } c.sides() }
fn in_a_loop() { let mut x = 1; while x < 9 { let d: &dyn Shape = &Lent(&x); let n = d.clone().sides(); x += n; } }
fn two_apart(e: &dyn Shape) -> u8 { let mut x = 1; let d: &dyn Shape = &Lent(&x); let a = d.clone(); let b = e.clone(); drop(a); x = 2; b.sides() + x }

fn gives<'a>(d: &dyn Holds<'a>) -> &'a u8 { d.clone().get() }
fn bad_gives_longer<'a>(d: &dyn Holds<'a>) -> &'static u8 { d.clone().get() }
fn keeps_its_bound<'a>(d: &(dyn Holds<'a> + 'static)) -> Box<dyn Holds<'a>> { Box::new(d.clone()) }
fn takes<'a>(d: &mut dyn Holds<'a>, it: &'a u8) { d.me().set(it) }
fn bad_takes_a_local<'a>(d: &mut dyn Holds<'a>) { let y = 2; d.me().set(&y) }
fn bad_takes_it_later() -> u8 { let mut l = Lent(&1); let d: &mut dyn Holds<'_> = &mut l; let m = d.me(); { let y = 2; m.set(&y); } *l.0 }
fn bad_hides_a_later_loan() { let _b: Box<dyn Any + '_>; let y = 2; let d: &dyn Holds<'_> = &Lent(&1); _b = Box::new(d.with(&y)); }

// Each use of an impl at the hidden type has to meet its bounds.
trait Keep { fn keep(self) -> Box<dyn Shape>; }
impl<T: Shape + 'static> Keep for T { fn keep(self) -> Box<dyn Shape> { Box::new(self) } }

fn kept_twice(d: &(dyn Shape + 'static), stop: bool) -> Box<dyn Shape> { let c = d.clone(); if stop { c.keep(); loop {} } c.keep() }
fn bad_second_use(stop: bool) -> Box<dyn Shape> { let x = 1; let d: &dyn Shape = &Lent(&x); let c = d.clone(); if stop { c.keep(); loop {} } c.keep() }

// The call that opens a `dyn` may not run, so its trait's bounds say nothing of the function's own types.
trait Base { fn me(&self) -> &Self; }
trait Store<X: 'static>: Base {}
trait Keyed: Base { type Key: 'static; }

fn only_opens<T>(d: &dyn Store<T>) { d.me(); }
fn stored<T: 'static>(it: T, d: Option<&dyn Store<T>>) -> Box<dyn Any> { if let Some(d) = d { d.me(); } Box::new(it) }
fn bad_stored<T>(it: T, d: Option<&dyn Store<T>>) -> Box<dyn Any> { if let Some(d) = d { d.me(); } Box::new(it) }
fn bad_keyed<T>(it: T, d: Option<&dyn Keyed<Key = T>>) -> impl Any + 'static { if let Some(d) = d { d.me(); } it }
