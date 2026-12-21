// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers, whose types hold their contracts.

pub mod as_closures;
pub mod defaults;
mod handles;
pub mod making;

use core::mem::replace;

pub fn twice<T>(step: fn(&mut T, T) -> T, place: &mut T, value: T) -> T
    requires { specs.Swaps step-fn step }
    ensures { result ≡ value }
{
    let again = step;
    let old = step(place, value);
    again(place, old)
}

pub fn flip(place: &mut bool, value: bool) -> bool
    ensures { (place.new ≡ value) × (result ≡ place.old) }
{
    let old = *place;
    *place = value;
    old
}

pub fn by_own_function() -> bool
    ensures { result ≡ true }
{
    let mut place = false;
    twice(flip, &mut place, true)
}

/// The pointer is in a promoted value.
pub fn by_a_static() -> bool
    ensures { result ≡ true }
{
    let mut place = false;
    let steps: &'static (fn(&mut bool, bool) -> bool,) = &(flip,);
    twice(steps.0, &mut place, true)
}

pub fn by_generic_function<T>(place: &mut T, value: T) -> T
    ensures { result ≡ value }
{
    twice(replace::<T>, place, value)
}

fn ignore(_step: fn(u8) -> u8) {}

pub fn to_a_function_of_pointers() {
    let _pointer: fn(fn(u8) -> u8) = ignore;
}

#[derive(Clone, Copy)]
pub struct Test(fn(&u8) -> bool);

fn is_zero(byte: &u8) -> bool {
    *byte == 0
}

pub fn zero_test() -> Test {
    Test(is_zero)
}

pub fn passes(test: &Test, byte: u8) -> bool {
    (test.0)(&byte)
}
