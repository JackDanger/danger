// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::{Measure, Weigh};

struct Sack<T: Drop>(T);

impl<T: Drop> Drop for Sack<T> {
    #[total]
    fn drop(&mut self) {}
}

struct Load<T: Drop + Weigh>(T);

impl<T: Drop + Weigh> Drop for Load<T> {
    #[total]
    fn drop(&mut self) {}
}

struct Scale;

impl Measure for Scale {
    #[total]
    fn measure<W: Weigh>(&self, it: &W) -> u8 {
        it.weight()
    }
}

#[total]
fn half(number: u8) -> u8
    requires { 0 < number }
    ensures { result ≡ number / 2 }
    ensures is_less { result < number }
{
    number / 2
}

#[total]
fn weigh<W: Weigh>(it: &W) -> u8 {
    it.weight()
}

#[never_panics]
fn wait_for<W: Weigh>(it: &W) {
    while it.weight() == 0 {}
}

#[partial]
fn anything(number: u8) -> u8 {
    assert!(number != 0);
    number
}
