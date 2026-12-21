// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic `async fn`s, which are compiled before their types are known.

use core::future::Future;
use core::task::{Context, Poll};

/// Is pending once, and then ready.
#[derive(Drop)]
struct Pause(bool);

impl Future for Pause {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        Poll::Pending
    }

    fn finish(pin self) {}
}

pub async fn later<T: Drop>(value: T) -> T {
    Pause(false).await;
    value
}

/// Notes where the value is, before and after an `await`.
pub async fn locate<T: Drop>(value: T, addresses: &mut [usize; 2]) {
    addresses[0] = &raw const value as usize;
    Pause(false).await;
    addresses[1] = &raw const value as usize;
}

/// The future that it awaits points into its frame.
pub async fn swapped<T: Drop>(mut left: T, mut right: T) -> (T, T) {
    swap_later(&mut left, &mut right).await;
    (left, right)
}

async fn swap_later<T>(left: &mut T, right: &mut T) {
    Pause(false).await;
    core::mem::swap(left, right);
}

/// Each of its four states has other values to drop.
pub async fn in_turn<T: Drop>(first: T, second: T, third: T, is_early: bool) {
    Pause(false).await;
    if is_early {
        drop(first);
    }
    let _second = Some(later(second).await);
    Pause(false).await;
}

/// The two futures share a field.
pub async fn both<A: Future + Drop, B: Future + Drop>(first: A, second: B) -> (A::Output, B::Output)
where
    A::Output: Drop,
{
    (first.await, second.await)
}

pub async fn map<A: Future + Drop, T, F: FnOnce(A::Output) -> T + Drop>(future: A, function: F) -> T {
    let output = future.await;
    function(output)
}

/// Gives the first output, and cancels the other future. Both are pinned in its frame.
pub async fn race<T, A: Future<Output = T> + Drop, B: Future<Output = T> + Drop>(
    mut first: A,
    mut second: B,
) -> T {
    Race(&pin mut first, &pin mut second).await
}

#[derive(Drop)]
struct Race<'a, A, B>(&'a pin mut A, &'a pin mut B);

impl<'a, T, A: Future<Output = T> + Drop, B: Future<Output = T> + Drop> Future for Race<'a, A, B> {
    type Output = T;

    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<T> {
        match A::poll(&pin mut *self.0, context) {
            Poll::Ready(output) => Poll::Ready(output),
            Poll::Pending => B::poll(&pin mut *self.1, context),
        }
    }

    fn finish(pin self) {}
}
