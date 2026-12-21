// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Recursion, directly and through a generic function that was proved first.

#![total]

pub fn settle(again: bool) -> bool {
    if again { settle(false) } else { true }
}

pub trait Run {
    fn run(self) -> bool;
}

pub fn apply<T: Run>(value: T) -> bool
    total_if { T-Run.run-total_if this-call value }
    panics_only_if { T-Run.run-allows this-call value panic }
    spec defaults { record { ends = λ bounds. (bounds.0).0 value; panics = λ cause. inl (inl (value, cause)) } }
{
    value.run()
}

impl Run for bool {
    fn run(self) -> bool {
        if self { apply(false) } else { true }
    }
}

pub trait Signal {
    fn is_on(&self) -> bool;
    fn is_off(&self) -> bool;
}

/// Calling another method of the same impl is no cycle.
impl Signal for bool {
    fn is_on(&self) -> bool {
        *self
    }

    fn is_off(&self) -> bool {
        !self.is_on()
    }
}

/// It has no goals.
pub fn apply_twice<T: Run>(value: T) -> bool {
    apply(apply(value))
}

pub fn send<F: FnOnce(bool) + Send + 'static + Unconditional>(work: F) {
    work(false)
}

/// Its closure is in its cycle, and has to run on any thread at any time.
pub fn pass_on(again: bool) {
    if again {
        send(|_: bool| pass_on(false))
    }
}
