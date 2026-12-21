// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A header finds the same built-in witnesses as a body does.

#![dialect(Rust)]

use std::cell::Cell;
use std::iter::{Filter, Map, Peekable};
use std::slice::Iter;

trait Job {
    type Out;
}

struct Task<T>(T);

impl<T: Send> Job for Task<T> {
    type Out = u8;
}

struct Pool<J: Job>(J, Option<J::Out>);

struct Local(u8);

type Sendable<'a> = (Local, [&'a u8; 2], &'a mut Cell<u8>, fn(), Box<dyn Send>);

struct Sent<'a>(Pool<Task<Sendable<'a>>>);

fn sent(it: Sendable<'_>) -> Sent<'_> {
    Sent(Pool(Task(it), None))
}

struct Holder<T, U>(T, fn(U));

struct Next<I: Iterator>(I::Item);

type Generic = Holder<Next<Iter<'static, Local>>, *mut u8>;

struct Held(Pool<Task<Generic>>);

fn held(it: Generic) -> Held {
    Held(Pool(Task(it), None))
}

type Picks = fn(&(u8, u8)) -> &u8;

struct Picked<'a>(Peekable<Filter<Map<Iter<'a, (u8, u8)>, Picks>, fn(&&u8) -> bool>>);

fn picked(pairs: &[(u8, u8)], pick: Picks, keep: fn(&&u8) -> bool) -> Picked<'_> {
    Picked(pairs.iter().map(pick).filter(keep).peekable())
}

fn outlives_the_pairs(it: &mut Picked<'_>) -> Option<&'static u8> {
    it.0.next()
}
