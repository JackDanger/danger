// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::Mutex;

#[derive(Drop)]
struct Queue<'a>(Mutex<Option<&'a u8>>);

impl<'a> Queue<'a> {
    fn spawn<F: FnOnce(&Queue<'a>) + Drop + 'a>(&self, _task: F) {}
}

fn run<'a, F: FnOnce(&Queue<'a>) + Drop + 'a>(_first: F) {}

fn task_spawns_a_task(r: &mut u8) { run(move |q| q.spawn(move |_| *r = 1)) }
fn bad_passed_up<'a>(q: &Queue<'a>, r: &mut u8) { q.spawn(move |q| q.spawn(move |_| *r = 1)) }
fn bad_queue_escapes() { run(|q| q.spawn(move |_| q.spawn(|_| {}))) }
fn bad_borrows_its_local() { run(|q| { let mut x = 0u8; let r = &mut x; q.spawn(move |_| *r = 1) }) }
fn bad_shares_a_mut(r: &mut u8) { run(move |q| { let again = &mut *r; q.spawn(move |_| *again = 1); *r = 2 }) }

fn used_up(mut x: u8) -> u8 { let mut add = || x = 1; add(); x }
fn bad_still_captured(mut x: u8) { let mut add = || x = 1; x = 2; add(); }

fn stores_a_capture<'a>(mut out: &'a u8, x: &'a u8) -> &'a u8 { let mut set = || out = x; set(); out }
fn bad_stores_a_capture<'a>(mut out: &'a u8, x: &u8) -> &'a u8 { let mut set = || out = x; set(); out }

fn each<F: FnMut(&u8) + Drop>(mut f: F) { let x = 1; f(&x) }
fn bad_stores_an_argument(mut out: &u8) { each(|x| out = x); read(out) }

fn call<R, F: Fn() -> R + Drop>(f: F) -> R { f() }
fn returns_a_capture(x: &u8) -> &u8 { call(|| x) }
fn bad_returns_a_local(_k: &u8) -> &u8 { let x = 1; call(|| &x) }

fn read(_: &u8) {}

#[derive(Drop)] struct Visitor<F: Fn(&u8)>(F);
fn returns_a_visitor() { let _f = || Visitor(|_p: &u8| {}); }

fn bad_result_outlives_argument() -> u8 { let f = |x: &u8| x; let r; { let a = 1u8; r = f(&a); } *r }

fn as_a_pointer<'a>() -> fn(&'static u8) -> &'a u8 { |x| x }
fn bad_as_a_pointer<'a>() -> fn(&'a u8) -> &'static u8 { |x| x }
fn bad_as_a_pointer_later<'a>() -> fn(&'a u8) -> &'static u8 { let f = |x| x; call(|| f as fn(&'a u8) -> &'static u8) }

fn keep<T: Drop + 'static>(_: T) {}
fn pointer_keeps<T: Drop + 'static>() -> fn(T) { |x| keep(x) }
fn bad_pointer_keeps<T: Drop>() -> fn(T) { |x| keep(x) }
fn bad_pointer_captures(x: u8) -> fn() -> u8 { move || x }
