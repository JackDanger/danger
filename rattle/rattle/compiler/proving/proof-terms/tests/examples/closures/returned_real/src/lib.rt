// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller's proof sees the real type of an `impl Trait`.

use core::future::Future;

fn small(n: u8) -> u8
    requires { n < 10 }
{
    n + 1
}

/// Its result has a private function's clauses.
pub fn path() -> impl Fn(u8) -> u8 + Drop {
    small
}

pub fn calls_path() -> u8 {
    path()(1)
}

pub fn with_a_ghost(n: u8) -> impl Fn() -> u8 + Drop
    ghost most: { ℕ }
    requires { n ≤ most }
{
    move || n
}

fn lend<'a>(it: &'a mut u8) -> impl FnMut() + Drop + 'a {
    move || *it = 1
}

pub fn lends(mut n: u8) -> u8 {
    lend(&mut n)();
    n
}

/// Its first lifetime is `'static`.
fn mixed<'a>(it: &'a u8) -> impl Copy + Sync + 'a {
    (&1u8, it)
}

fn share<T: Sync>(_: &T) {}

pub fn shares(n: u8) {
    share(&mixed(&n))
}

async fn discard<T: Drop>(_it: T) {}

pub fn beside_a_closure(n: u8) -> impl Future<Output = ()> {
    let half = |it: u8| it / 2;
    discard(half(n))
}

pub fn at_other_types<A: Drop, B: Drop>(a: A, b: B) -> impl Future<Output = ()> {
    discard((b, a))
}

pub fn at_a_reference(it: &u8) -> impl Future<Output = ()> {
    discard(it)
}

pub fn with_an_associated_type<I: Iterator + Drop>(mut all: I) -> impl Future<Output = ()>
where
    I::Item: Drop,
{
    async move {
        all.next();
    }
}

struct Owned(u8);

impl Drop for Owned {
    fn drop(&mut self) {}
}

/// Its real type doesn't use the lifetime.
fn owned(it: &u8) -> impl Drop {
    Owned(*it)
}

fn run(work: impl FnOnce() -> u8 + Drop + core::marker::Unconditional) -> u8 {
    work()
}

pub fn captures_it(it: &u8) -> u8 {
    let held = owned(it);
    run(move || {
        let _held = held;
        *it
    })
}
