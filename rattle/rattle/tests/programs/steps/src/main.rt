// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that is proved to end, though it calls through a function pointer. The function allocates, so a
//! destructor that points to it has to declare that it uses the heap.

use access::thread_local;
use std::alloc::Global;

fn once(step: fn(u8) -> u8, value: u8) -> u8
    requires { specs.Halves step-fn step }
    ensures { result ≡ value / 2 }
    total_if { step-fn-is_total ≡ true }
    panics_only_if { ⊥ }
{
    step(value)
}

#[total]
fn twice(step: fn(u8) -> u8, value: u8) -> u8
    requires halves { specs.Halves step-fn step }
    requires ends { step-fn-is_total ≡ true }
    ensures { result ≡ value / 2 / 2 }
{
    once(step, once(step, value))
}

#[total]
fn halve(value: u8) -> u8
    ensures { result ≡ value / 2 }
{
    Box::into_inner(Box::new(value / 2))
}

struct Last(u8);

impl Drop for Last {
    #[total]
    fn drop(&mut self) {
        twice(halve, self.0);
    }
}

thread_local! {
    #[uses(Global)]
    static LAST: Option<Last> = None;
}

#[total]
fn main() -> u8
    ensures { result ≡ 3 }
{
    twice(halve, 12)
}
