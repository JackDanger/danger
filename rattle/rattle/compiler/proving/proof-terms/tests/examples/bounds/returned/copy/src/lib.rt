// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` is `Copy` to its callers if it says so.

fn two<T: Copy>(it: T) -> (T, T) {
    (it, it)
}

fn pair() -> impl Copy {
    (1u8, 2u8)
}

pub fn passed_on() {
    two(pair());
}

fn above(limit: u8) -> impl Fn(u8) -> bool + Unconditional + Copy {
    move |it| it > limit
}

pub fn used_twice(it: u8) -> bool {
    let test = above(1);
    let other = test;
    test(it) && other(it)
}

/// It is `Copy` only since `T` is.
fn hidden<T: Copy, Unused: Drop>(it: T, _: Unused) -> impl Copy {
    (it, 0u8)
}

fn borrowed<'a, T>(it: &'a T) -> impl Copy + 'a {
    it
}

/// Its proof rests on the others'.
fn nested() -> impl Copy {
    hidden(hidden(pair(), 1u8), 2u16)
}

fn negated<F: Fn(u8) -> bool + Copy>(test: F) -> impl Copy {
    move || test
}

pub fn each<T: Copy>(it: T, owned: &Option<u8>) {
    two(hidden(it, 0u8));
    two(borrowed(owned));
    two((nested(), Some(negated(above(2)))));
}

/// These call each other, but neither's proof of `Copy` may assume the other's.
fn even(n: u8) -> impl Copy {
    if n > 0 {
        two(odd(0));
    }
    true
}

fn odd(n: u8) -> impl Copy {
    two(even(n));
    false
}
