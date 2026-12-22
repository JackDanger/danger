// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ghost parameters, of a function and as a closure sees them, and members that a call picks.

#![total]

use core::marker::Brand;

pub fn keep(value: u8) -> u8
    ghost limit: { ℕ }
    requires { value < limit }
    ensures { result < limit }
{
    value
}

pub fn keep_twice(value: u8) -> u8
    ghost limit: { ℕ }
    requires { value < limit }
    ensures { result < limit + 1 }
{
    let once = keep(value);
    keep(once)
}

pub fn small() -> u8
    ensures { result < 5 }
{
    keep_twice(3)
}

pub fn at_most(value: u8) -> u8
    ensures { result < value + 1 }
{
    keep(value)
}

fn keep_count(count: usize) -> usize
    ghost wanted: { ℕ }
    requires { count ≡ wanted }
    ensures { result ≡ wanted }
{
    count
}

/// This pick reads a generic argument, so it is given apart, and is shown to read no last value.
pub fn count<T>(items: &[T]) -> usize
    ensures { result ≡ length items.now }
{
    keep_count(items.len())
}

pub fn in_a_closure(value: u8) -> u8
    ghost limit: { ℕ }
    requires { value < limit }
    ensures { result < limit }
{
    let kept = |inner: u8| -> u8
        requires { inner < limit }
        ensures { result < limit }
    {
        keep(inner)
    };
    kept(value)
}

pub trait Key {
    ghost key: { ℕ };
}

impl Key for Brand {
    ghost key = { 0 };
}

fn work<K: Key>(opening: u8) -> u8
    requires { opening ≡ K-Key.key }
    ensures { result ≡ K-Key.key }
{
    opening
}

pub fn after_a_join(value: u8, twice: bool) -> u8
    ensures { result < value + 1 }
{
    if twice {
        work::<Brand>(value);
    }
    keep(work::<Brand>(value))
}
