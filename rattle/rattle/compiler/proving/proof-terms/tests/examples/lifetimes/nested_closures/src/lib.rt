// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure assumes the bounds between lifetimes that those it calls do.

pub fn passes_on_a_capture() -> u8 {
    let local = 1u8;
    let inner = |_: &u8| &local;
    let middle = |key: &u8| inner(key);
    let outer = || middle(&local);
    *outer()
}

pub fn passes_on_an_argument<'a>(text: &'a str) -> usize {
    let inner = |line: &'a str| line.len();
    let outer = |line| inner(line);
    outer(text)
}

fn within<'s>(_: &'s core::cell::Cell<&'s u8>, _: &u8) {}

fn call_once<F: FnOnce() + Unconditional>(work: F) {
    work()
}

/// Two of the closure's lifetimes are equal, and it borrows a capture.
pub fn keeps_a_scope<'s>(scope: &'s core::cell::Cell<&'s u8>, number: u8) {
    call_once(move || within(scope, &number))
}
