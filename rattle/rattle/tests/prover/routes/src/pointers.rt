// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `fn()` and `unsafe fn()` are two types, so bounds at them share no members.

pub trait Tag<K> {
    ghost value: { ℕ };

    fn tag(&self) -> u8
        ensures { result ≡ value };
}

#[derive(Drop)]
pub struct Tagged;

impl Tag<fn()> for Tagged {
    ghost value = { 0 };

    fn tag(&self) -> u8 {
        0
    }
}

impl Tag<unsafe fn()> for Tagged {
    ghost value = { 1 };

    fn tag(&self) -> u8 {
        1
    }
}

fn has_one_tag<T: Tag<fn()> + Tag<unsafe fn()>>(it: &T) -> bool {
    <T as Tag<fn()>>::tag(it) == <T as Tag<unsafe fn()>>::tag(it)
}

pub fn at_two_impls() -> bool {
    has_one_tag(&Tagged)
}

/// Nor do they share a contract, so each parameter names its own.
pub fn with_two_contracts(first: fn(), second: unsafe fn())
    requires { first-fn-is_total ≡ true }
    requires { second-fn-is_total ≡ false }
{}
