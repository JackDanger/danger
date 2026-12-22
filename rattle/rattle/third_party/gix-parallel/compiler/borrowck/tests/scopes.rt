// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

use std::marker::PhantomData;

#[derive(Drop)]
struct Scope<'scope, 'env>(PhantomData<&'scope mut &'scope ()>, PhantomData<&'env mut &'env ()>);

impl<'scope, 'env> Scope<'scope, 'env> {
    fn spawn<F: FnOnce() + Drop + 'scope>(&self, _task: F) {}
    fn keep(&self, _it: &'scope u8) {}
}

fn scope<'env, F: for<'scope> FnOnce(&'scope Scope<'scope, 'env>) -> T, T>(work: F) -> T { work(&Scope(PhantomData, PhantomData)) }
fn read(_: &u8) {}

fn keeps_a_capture(x: u8) { scope(|s| s.keep(&x)) }
fn lends_a_capture(mut x: u8) -> u8 { scope(|s| s.spawn(|| x = 1)); x }
fn lends_a_parameter<'a>(x: &'a u8) { scope(|s| s.spawn(move || read(x))) }
fn lends_any_type<T: Drop>(x: T) { scope(|s| s.spawn(move || drop(x))) }
fn nested(mut x: u8) -> u8 { scope(|s| s.spawn(|| s.spawn(|| x = 1))); x }
fn two_scopes(x: u8) { scope(|s| scope(|t| { t.spawn(|| s.spawn(|| read(&x))) })) }

fn bad_keeps_a_local() { scope(|s| { let x = 1; s.keep(&x) }) }
fn bad_keeps_its_own_capture(x: u8) { scope(move |s| s.keep(&x)) }
fn bad_changes_a_lent_capture(mut x: u8) { scope(|s| { s.spawn(|| read(&x)); x = 1 }) }
fn bad_lends_twice(mut x: u8) { scope(|s| { s.spawn(|| x = 1); s.spawn(|| x = 2) }) }
fn bad_nested_local() { scope(|s| s.spawn(|| { let x = 1; s.keep(&x) })) }
fn bad_inner_scope_in_outer() { scope(|s| scope(|t| s.spawn(|| t.spawn(|| {})))) }
fn bad_outer_keeps_a_local() { scope(|s| { let x = 1; scope(|_| s.keep(&x)) }) }
fn bad_scope_escapes() { let mut out = None; scope(|s| out = Some(s)); }

fn with_env<'env, F: for<'scope> FnOnce(&'scope Scope<'scope, 'env>)>(_env: &mut &'env u8, work: F) { scope(work) }
fn outlives_env<'a>(env: &mut &'a u8, x: &'a u8) { with_env(env, |s| s.keep(x)) }
fn bad_shorter_than_env<'a>(env: &mut &'a u8, x: u8) { with_env(env, |s| s.keep(&x)) }

fn unrelated<'env, F: for<'scope> FnOnce(Scope<'scope, 'env>) + Drop>(_work: F) {}
fn bad_unrelated(x: u8) { unrelated(|s| s.keep(&x)) }
