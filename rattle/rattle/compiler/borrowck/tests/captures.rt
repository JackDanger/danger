// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn keep<T: 'static>(_: T) {}
fn once<R>(f: impl FnOnce() -> R) -> R { f() }

// A closure outlives whatever its captures do.

fn ignores_a_parameter<T>(_: T) { keep(|| {}) }
fn uses_a_bound<T: Default>() -> Box<dyn Fn() -> T> { Box::new(|| T::default()) }
fn names_a_lifetime<'a>() -> Box<dyn Fn(&'a u8) -> &'a u8> { Box::new(|x| x) }
fn in_a_tuple<T>(_: T) { keep(Some((1, || {}))) }
fn in_a_closure<T>(_: T) { let inner = || {}; keep(move || inner()) }
fn composes<A, B, C>(f: impl Fn(A) -> B + 'static, g: impl Fn(B) -> C + 'static) -> Box<dyn Fn(A) -> C> { Box::new(move |x| g(f(x))) }
fn maps<'a, T, U>(all: &'a [T], f: impl Fn(&T) -> U + 'a) -> Box<dyn Iterator<Item = U> + 'a> { Box::new(all.iter().map(move |x| f(x))) }
fn bad_captures_a_parameter<T>(it: T) { keep(move || it) }
fn bad_captures_a_borrow<'a>(y: &'a u8) -> Box<dyn Fn(&'a u8) -> &'a u8> { Box::new(move |_| y) }
fn bad_captures_a_local<T>(_: T) { let x = 1; keep(|| x) }
fn bad_beside_a_closure<T>(it: T) { keep((|| {}, it)) }
fn bad_in_a_closure<T>(it: T) { let inner = move || it; keep(move || inner()) }

trait Command {}
struct Run<F: 'static>(F);
impl<F: Fn() + 'static> Command for Run<F> {}
fn returned<T>(_: T) -> impl Command { Run(|| {}) }
fn bad_returned<T>(it: T) -> impl Command { Run(move || { let _lent = &it; }) }

// One closure holds another, and a bound of their function has a lifetime.

fn drops_the_inner<'a>(_: impl Fn(&'a u8), all: Vec<&'a u8>) { let inner = move || all.len(); once(move || inner()); }
fn returns_the_inner<'a>(f: impl Fn(&'a u8) + Copy, x: &'a u8) { let outer = move || move || f(x); once(outer); }
fn bad_returns_the_inner<'a>(f: impl Fn(&'a u8) + Copy, x: &u8) { let outer = move || move || f(x); once(outer); }

// A capture's type has one of the function's bounds, at its lifetime.

trait Reads<'a> { type Token; }
struct Reader<'a, T: Reads<'a>>(&'a u8, T, T::Token);
fn drops_a_capture<'a, T: Reads<'a>>(it: Reader<'a, T>) { once(move || { let _lent = &it; }) }
fn bad_other_lifetime<'a, T: Reads<'a>>(it: Reader<'a, T>, x: &u8) { once(move || { Reader(x, it.1, it.2); }) }

// A closure doesn't bind a lifetime that came from another binder.

fn lends(_: impl FnMut(&u8) -> &u8) {}
fn by_key<K>(_: K, _: impl Fn(&bool) -> K) {}
fn gives_the_outer_lifetime() { lends(|key| { by_key(key, |_| key); key }) }
fn with_no_bound() { lends(|key| { let get = |_: bool| key; get(true) }) }
fn from_a_pointer(f: fn(&u8) -> &u8, x: &u8) -> u8 { let y = f(x); *once(|| y) }
fn bad_keeps_the_outer_lifetime(mut out: &u8) { lends(|key| { out = once(|| key); key }) }
fn bad_gives_its_own_lifetime() { by_key(&true, |row| row) }

// A closure that it has by value isn't checked again when its body borrows a capture.

trait Kept {
    ghost tag: { ℕ } = { 0 };
}
impl Kept for &u8 {}
struct Keeper<T: Kept>(T);
fn borrows_then_moves(it: Keeper<&u8>) { once(|| { let _lent = &it; it }); }

// A closure that only reads through a slice or a `dyn` borrows what it points to.

trait Counter { fn get(&self) -> u8; fn reset(&mut self); }
fn gives_a_part(all: &mut [u8], end: Option<usize>) -> Option<&[u8]> { end.map(|it| &all[..it]) }
fn returns_a_reader(all: &mut [u8]) -> impl Fn(usize) -> u8 { |index| all[index] }
fn returns_a_getter(it: &mut dyn Counter) -> impl Fn() -> u8 { || it.get() }
fn returns_two_deep(all: &mut [u8]) -> impl Fn() -> u8 { || once(|| all[0]) }
fn returns_a_matcher(all: &mut [u8]) -> impl Fn() -> u8 { || match *all { [it, ..] if it > 1 => it, _ => 0 } }
fn points_elsewhere<'a>(mut all: &'a mut [u8], other: &'a mut [u8]) -> u8 { let read = || all[0]; all = other; all[0] = 1; read() }
fn reads_in_a_guard(all: &mut [u8]) { match all { [_, rest @ ..] if once(|| rest[0] > 1) => rest[0] = 0, _ => {} } }
fn bad_writes_meanwhile(all: &mut [u8]) -> u8 { let read = || all[0]; all[0] = 1; read() }
fn bad_resets_meanwhile(it: &mut dyn Counter) -> u8 { let read = || it.get(); it.reset(); read() }
fn bad_reads_a_local() -> impl Fn() -> u8 { let all: &mut [u8] = &mut [1]; || all[0] }
fn bad_outlasts_the_outer<'a>(pair: &mut (&'a mut [u8], u8)) -> Box<dyn Fn() -> u8 + 'a> { Box::new(|| pair.0[0]) }

// A closure may borrow a pointer that has no `mut`, and write behind it.

fn show<T>(_: &T) {}
fn shows_and_writes(it: &mut u8) { once(|| { *it = 1; show(&it) }); *it = 2; }
fn shows_and_writes_a_slice(all: &mut [u8]) { once(|| { all[0] = 1; show(&all) }); all[0] = 2; }
fn bad_lends_the_pointer(it: &mut u8) { once(|| { *it = 1; show(&&mut it) }); }
fn bad_shows_meanwhile(it: &mut u8) { let write = || { *it = 1; show(&it) }; show(&it); once(write); }
fn bad_writes_while_shown(it: &mut u8) { once(|| { let shown = &it; *it = 1; show(shown) }); }
