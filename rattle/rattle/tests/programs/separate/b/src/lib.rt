// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The middle crate, which is all that `c` depends on.

use core::future::Future;
use core::marker::Model;
use core::task::{Context, Poll, Waker};

pub use a::Score;

pub struct Pair<T> {
    left: T,
    right: T,
}

impl<T> Model for Pair<T> {
    ghost Value = { T × T };
    ghost Pair = { λ left right. (left, right) };
}

impl<T> Pair<T> {
    #[total]
    pub fn new(left: T, right: T) -> Pair<T>
        ensures { result ≡ (left, right) }
    {
        Pair { left, right }
    }
}

impl<T: Score> Score for Pair<T> {
    ghost value = { λ pair. specs.larger (T-Score.value pair.0) (T-Score.value pair.1) };

    fn score(&self) -> u8
        total_if { specs.Both self.now λ half. T-Score.score-total_if this-call (record { now = half }) }
        panics_only_if { specs.Either self.now λ half. T-Score.score-allows this-call (record { now = half }) panic }
    {
        a::best(&self.left, &self.right)
    }
}

impl<T: Drop> Drop for Pair<T> {
    fn drop(&mut self)
        total_if { specs.Both self (T-Drop.drop-total_if this-call) }
        panics_only_if { specs.Either self (λ value. T-Drop.drop-allows this-call value panic) };
}

/// Its code depends on an inline body and two layouts of `a`, and its proof on none of them.
#[total]
pub fn baseline() -> u8
    ensures { result ≡ 1 }
{
    let tally = a::Tally::new(0);
    let mut future = a::ready(tally.count());

    let mut context = Context::from_waker(Waker::noop());
    match Future::poll(&pin mut future, &mut context) {
        Poll::Ready(count) => a::max(count, 1),
        Poll::Pending => 1,
    }
}
