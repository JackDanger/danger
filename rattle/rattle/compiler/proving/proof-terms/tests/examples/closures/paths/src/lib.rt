// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that is passed by name keeps its contract.

#![total]

fn apply<F: Fn(u8) -> u8 + Drop>(function: F, x: u8) -> u8
    requires { F-Fn.pre function x }
    ensures { F-Fn.post function x result }
{
    function(x)
}

fn next(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    x + 1
}

pub fn eight() -> u8
    ensures { result ≡ 8 }
{
    apply(next, 7)
}

#[track_caller]
fn located(x: u8) -> u8
    ensures { result ≡ x }
{
    x
}

/// The closure passes a location that no clause names.
pub fn tracked() -> u8
    ensures { result ≡ 5 }
{
    apply(located, 5)
}

fn update<F: FnOnce(&mut u8, u8)>(function: F, slot: &mut u8)
    requires { F-FnOnce.pre function (slot, 3) }
    ensures { F-FnOnce.post function (slot, 3) tt }
{
    function(slot, 3)
}

fn store(slot: &mut u8, value: u8)
    requires { slot.old < value }
    ensures { slot.new ≡ value }
{
    *slot = value;
}

pub fn lent() -> u8
    ensures { result ≡ 3 }
{
    let mut slot = 0;
    update(store, &mut slot);
    slot
}

fn with<T, R, F: FnMut(T) -> R + Drop + Unconditional>(mut function: F, value: T) -> R {
    function(value)
}

fn discard<T: Drop>(_: T) {}

pub trait Weight {
    fn weight(&self) -> u8;
}

impl Weight for bool {
    fn weight(&self) -> u8 {
        1
    }
}

/// Each of these ends if the function's own bounds do, so there is no goal.
pub fn by_bounds<T: Drop + Weight>(value: T) {
    with(T::weight, &value);
    with(Weight::weight, &true);
    with(discard, value);
}

fn small(x: u8)
    total_if { x < 4 }
    panics_only_if { 2 < x }
{}

fn at<F: FnOnce(u8) + Unconditional>(function: F, x: u8)
    total_if { F-FnOnce.call_once-total_if this-call function x }
    panics_only_if { F-FnOnce.call_once-allows this-call function x panic }
{
    function(x)
}

pub fn conditional() {
    at(small, 1)
}

#[partial]
fn quiet(x: u8) -> u8
    spec { λ run. total (λ _ _. no_effects) (λ _ x. 0 < x) run (λ _ x result. result ≡ x) }
{
    x
}

/// A spec's conditions are at every call, and at some.
#[partial]
pub fn specified() -> u8
    ensures { result ≡ 1 }
{
    apply(quiet, 1)
}

fn keep<level m, F: FnOnce<m>(u8) -> u8 + Drop>(_: F) {}

/// The closure's level is below the logic's, and then the function that it names has a level.
pub fn leveled() {
    keep::<0, _>(next);
    with(keep::<0, _>, |x: u8| x);
}
