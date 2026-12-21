// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds, methods and drops.

#![total]

pub mod associated;

pub trait Score {
    fn score(self) -> bool
        ensures { result ≡ true };
}

impl Score for bool {
    fn score(self) -> bool {
        true
    }
}

pub fn best<T: Score>(value: T) -> bool
    ensures { result ≡ true }
{
    value.score()
}

pub fn passed_on<T: Score>(value: T) -> bool {
    best(value)
}

pub fn at_bool() -> bool {
    best(false)
}

#[partial]
pub fn partially() -> bool {
    best(false)
}

pub fn directly() -> bool {
    false.score()
}

pub fn discard<T: Drop>(value: T) {}

pub fn overwrite<T: Drop>(place: &mut T, value: T) {
    *place = value;
}

pub fn maybe<T: Drop>(flag: bool, value: T) {
    if flag {
        discard(value);
    }
}

pub trait Source {
    type Key;
    type Item;

    fn next(&self) -> Self::Item;
}

// MIR has no term for `S::Key` in these three.

pub fn next_for<S: Source>(source: &S, key: &S::Key) -> S::Item {
    source.next()
}

pub async fn later_for<S: Source>(source: &S, key: &S::Key) -> S::Item {
    source.next()
}

pub async fn only_bounded<S: Source>()
where
    S::Key: Send,
{
}

// A bound fixes `Output` to a type that nothing else in the declaration names.

pub trait Check {
    fn check(&self);
}

pub struct Wrap<F>(pub F);

impl<F: Fn() -> bool> Check for Wrap<F> {
    fn check(&self) {}
}

pub async fn with_check<F: Fn() -> u16>(check: &F) {}

pub struct Checker<F: Fn() -> u16>(pub F);
