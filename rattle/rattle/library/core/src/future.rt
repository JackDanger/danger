// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computations that can stop, and go on when they are polled again.

mod references;
mod sources;

pub use sources::{Pending, PollFn, Ready, pending, poll_fn, ready};
use crate::object::PinDyn;
use crate::task::{Context, Poll};

/// Dropping a future before it is ready cancels it. One that isn't `Drop` has to be finished.
#[lang = "future"]
pub trait Future<level m> {
    type Output;

    /// Polling can take a future from `start` to `now`, with this as its latest result. One that
    /// hasn't been polled yet counts as `Pending`.
    ghost reaches: { (start now : Self) → Poll Self-Output → Type m } = { λ _ _ _. Unit {m} };

    /// What finishing a future shows, as `dropped` does for a drop.
    ghost finished: { Self → Type m } = { λ _. Unit {m} };

    /// Its next poll is sure to be pending. A loop's turn that awaits it needs no falling measure.
    ghost suspends: { Self → Bool } = { λ _. false };

    /// A future that was ready may panic if it is polled again, and an `async fn`'s does.
    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<Self::Output>
        ensures advances { (start : Self) → reaches start self.old Poll.Pending → reaches start self.new result }
        ensures can_finish { (output : Self-Output) → result ≡ Poll.Ready output → (start : Self) × reaches start self.new result }
        ensures waits { (output : Self-Output) → result ≡ Poll.Ready output → suspends self.old ≡ false };

    /// Uses up a future that was ready. An `await` ends with this.
    fn finish(pin self)
        requires { (start : Self) × (output : Self-Output) × reaches start self (Poll.Ready output) }
        ensures { finished self };
}

pub trait DynFuture {
    type Output;

    fn poll(this: PinDyn<'_, Self>, context: &mut Context<'_>) -> Poll<Self::Output>;
}

/// A value that can be made into a future. An `await` calls it on what isn't one.
#[lang = "into_future"]
#[default_in_dyn]
pub trait IntoFuture<level m> {
    type Output;
    type IntoFuture: Future<m, Output = Self::Output>;

    /// How a value relates to the future that is made of it. The type is named apart from the trait.
    ghost into_future_gives: { Self → Self-IntoFuture-2 → Type 0 } = { λ _ _. ⊤ };

    fn into_future(self) -> Self::IntoFuture
        ensures { into_future_gives self result };
}

impl<level m, T, F: Future<m, Output = T>> IntoFuture<m> for F {
    type Output = T;
    type IntoFuture = F;

    ghost into_future_gives = { λ it made. made ≡ it };

    fn into_future(self) -> F {
        self
    }
}

/// Has room for either. A coroutine keeps the futures that it awaits in one.
#[lang = "overlap"]
pub enum Overlap<A, B> {
    First(A),
    Second(B),
}
