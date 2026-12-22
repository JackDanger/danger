// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 01 02 99 03 99 04 99 05 99 06 07 99 08 99 09 99 10 99 returns 0

mod support;
use support::*;

fn direct<F: FnOnce(u32) -> u32>(f: F) { say(f(99)); }

fn boxed(f: Box<dyn FnOnce(u32) -> u32 + Drop>) { say(f(99)); }

fn four(n: u32) -> u32 { say(4); n }

fn nine(n: u32) -> u32 { say(9); n }

fn main() -> u8 {
    let (a, b, c, big) = (L(1), L(2), L(3), [5u32; 40]);
    direct(move |n| { drop(a); n + b.get() - 2 });
    direct(as_fn(move |n| n + c.get() - 3));
    direct(four);
    direct(move |n| { say(big[39]); n });

    let (a, b, c, d) = (L(6), L(7), L(8), L(10));
    boxed(Box::new(move |n| { drop(a); n + b.get() - 7 }));
    boxed(Box::new(as_fn(move |n| n + c.get() - 8)));
    boxed(Box::new(nine));
    let unused: Box<dyn FnOnce() + Drop> = Box::new(move || drop(d));
    drop(unused);
    say(99);
    0
}

fn as_fn<F: Fn(u32) -> u32>(f: F) -> F { f }
