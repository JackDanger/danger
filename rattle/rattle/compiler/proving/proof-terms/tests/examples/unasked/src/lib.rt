// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conditions that hold whatever the arguments are, and so are no goals.

mod derefs;
mod futures;
mod wrappers;

use core::process::abort;

fn digit(n: u32) -> u32 {
    n / 10 % 10
}

fn high_bits(n: u32) -> u32 {
    (n >> 28) << 1u8
}

fn with_closure() -> u8 {
    let seven = || 7u8;
    seven()
}

// Invariants.antt doesn't mention it, so each loop has the trivial invariant.
fn shift_out(mut n: u32, mut m: u32) -> u32 {
    while n != 0 {
        n = n >> 1;
        while m != 0 {
            m = m / 2;
        }
    }
    m
}

struct Noisy {
    count: u8,
}

impl Drop for Noisy {
    fn drop(&mut self) {
        nonzero(self.count);
    }
}

fn nonzero(n: u8) -> u8 {
    if n == 0 { abort() } else { n }
}

// A `!` has no values, so what follows a call of this needs no proof.
fn give_up() -> ! {
    abort()
}

#[never_panics]
fn spin() -> ! {
    loop {}
}

#[never_panics]
fn or_spin(it: Option<u8>) -> u8 {
    let Some(n) = it else { spin() };
    n
}

fn or_give_up(it: Option<u8>) -> u8 {
    match it {
        Some(n) => n,
        None => give_up(),
    }
}

// Nothing gives its pointer a contract, so it has the default one.
fn with_pointer(n: u32) -> u32 {
    let step: fn(u32) -> u32 = if n < 100 { digit } else { high_bits };
    step(n)
}

fn through(step: fn(u32) -> u32) -> u32
where
    fn(u32) -> u32: Unconditional,
{
    step(1)
}

fn copied(step: Option<fn()>) -> [Option<fn()>; 2] {
    [step, step]
}

fn quiet()
    requires { ⊤ }
    ensures { ⊤ }
    total_if { ⊤ }
    panics_only_if { ⊥ }
{
}

#[total]
fn also_quiet() {
    quiet()
}

fn ends_somehow(n: u8)
    total_if { n ≡ 0 }
    panics_only_if { n ≡ 1 }
{
    also_quiet()
}

fn may_panic(n: u8) -> u8
    panics_only_if { ⊤ }
{
    nonzero(n)
}

async fn pause() {}

/// Each argument has a slot of its own, and the return vacates both.
async fn hold_two<T: Drop>(first: T, second: T) {
    pause().await;
}

/// An invariant's record takes `generics`, so this variable has another name there.
pub fn named_like_a_parameter<T>(_: &T, mut generics: bool) -> bool {
    while generics {
        generics = false;
    }
    generics
}

// Calling an `async fn` always ends, but its closures promise only what its body does.
async fn with_partial_closure(n: u8) -> u8 {
    let checked = |it: u8| nonzero(it);
    pause().await;
    checked(n)
}

#[total]
async fn with_total_closure(n: u8) -> u8 {
    let half = |it: u8| it / 2;
    half(n)
}
