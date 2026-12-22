// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Code may assume the `T: 'static` that a `Kept<T>` implies only if its callers show that.

struct Kept<T: 'static>(T);

fn needs<T: 'static>() {}

// A method's result

trait Wrap: Sized { fn wrap(self) -> Kept<Self>; }

fn method<T: Wrap + 'static>(it: T) { it.wrap(); }
fn bad_method<T: Wrap>(it: T) { it.wrap(); }

trait Family { type Of<X>; }
trait Gives<U> { fn give(&self) -> Kept<U>; }

fn bad_family<T: Family, G: Gives<T::Of<u8>>>(it: G) { it.give(); }

// A future's output

async fn output<T: 'static>(it: T) -> Kept<T> { Kept(it) }
async fn passed_on<T>(it: Kept<T>) -> Kept<T> { it }
async fn bad_output<T>() -> Option<Kept<T>> { loop {} }

// An impl's header

trait Tagged<A>: Sized { fn run(self); }
impl<U> Tagged<*const Kept<U>> for U { fn run(self) { needs::<U>() } }

fn header<T: 'static>(it: T) { it.run() }
fn bad_header<T>(it: T) { it.run() }

trait Items<A>: Sized { fn items(self); }
impl<I: DoubleEndedIterator> Items<Kept<I::Item>> for I { fn items(self) { needs::<I::Item>() } }

fn item(all: &[u8]) { all.iter().copied().items() }
fn bad_item(all: &[u8]) { all.iter().items() }

trait Alone { fn alone(); }
impl<T> Alone for &'static T { fn alone() { needs::<T>() } }
impl<T> Alone for Kept<T> { fn alone() { needs::<T>() } }
