// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that end by a measure of a generic value, or only if their function's `total_if` holds.

pub trait Steps {
    ghost left: { Self → ℕ };

    fn step(&mut self) -> bool
        ensures { result ≡ true → left self.new < left self.old };
}

/// An impl's `left` may read a `&mut`'s last value, so the measure needs a bound.
#[total]
pub fn run<S: Steps>(steps: &mut S)
    requires { S-Steps.left steps.old < 256 }
{
    while steps.step() {}
}

pub fn run_any<S: Steps>(steps: &mut S)
    total_if { S-Steps.left steps.old < 256 × ((call : _) (it : _) → S-Steps.step-total_if call it) }
{
    while steps.step() {}
}

/// The bound may be a ghost, and then no constant limits `left`.
#[total]
pub fn run_within<S: Steps>(steps: &mut S)
    ghost most: { ℕ }
    requires { S-Steps.left steps.old ≤ most }
{
    while steps.step() {}
}

pub struct Countdown<'a> {
    pub count: &'a mut u64,
}

impl<'a> Steps for Countdown<'a> {
    ghost left = { λ it. it.count.old };

    #[total]
    fn step(&mut self) -> bool {
        if *self.count == 0 {
            return false;
        }
        *self.count -= 1;
        true
    }
}

/// It picks that ghost from its argument, which has a last value in it.
#[total]
pub fn count_down(countdown: &mut Countdown<'_>, is_logged: bool, runs: &mut u8) {
    if is_logged {
        *runs = 1;
    }
    run_within(countdown)
}

pub fn wait(is_ready: bool)
    total_if { is_ready ≡ true }
{
    while !is_ready {}
}

/// A `Waker`'s private field has last values in it, so this loop has a `-settled` goal.
#[total]
pub fn count(wakers: &[core::task::Waker]) -> usize {
    let mut index = 0;
    while index < wakers.len() {
        index += 1;
    }
    index
}
