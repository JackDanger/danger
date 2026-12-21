// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thing that can outlast an `await`.

use core::future::Future;
use core::task::{Context, Poll};

pub async fn ready(x: u8) -> u8
    ensures { result ≡ x }
{
    x
}

#[total]
pub async fn pause() {}

pub async fn set_later(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
    canceled { target.new ≡ target.old }
{
    pause().await;
    *target = value;
}

/// The frame points into itself.
pub async fn through_a_copy(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
    canceled { target.new ≡ target.old }
{
    let mut copy = 0;
    set_later(&mut copy, value).await;
    *target = copy;
}

pub async fn in_a_branch(is_slow: bool) {
    if is_slow {
        pause().await;
    } else {
        ready(1).await;
    }
}

pub async fn in_a_loop(mut is_first: bool) {
    while is_first {
        pause().await;
        is_first = false;
    }
}

#[total]
pub async fn always_returns() {
    pause().await;
}

#[derive(Drop)]
pub struct Ticket(u8);

fn spend(_ticket: Ticket) {}

pub async fn maybe_spent(is_spent: bool, ticket: Ticket) {
    if is_spent {
        spend(ticket);
    }
    pause().await;
}

struct Lease;

impl Drop for Lease {
    fn drop(&mut self) {}
}

/// The lease's drop flag is the only `bool` that it keeps, and is gone before the loop.
pub async fn loops_after_a_flag(count: u8) {
    {
        let lease = Lease;
        if count == 0 {
            drop(lease);
        }
        pause().await;
    }
    while count > 0 {
        if count > 1 {
            pause().await;
        }
    }
}

pub async fn returns_early(is_done: bool) -> u8 {
    let mut x = 0;
    set_later(&mut x, 1).await;
    if is_done {
        return x;
    }
    ready(x).await
}

pub async fn awaited_later(target: &mut u8) {
    let future = set_later(target, 1);
    pause().await;
    future.await;
}

async fn second<'a, 'b: 'a>(_first: &'a u8, second: &'b u8) -> &'a u8 {
    pause().await;
    second
}

pub async fn with_a_bound(x: &u8) -> u8 {
    *second(x, x).await
}

async fn inner<'a>(outer: &'a &u8) -> &'a u8 {
    pause().await;
    *outer
}

pub async fn with_an_implied_bound(x: &u8) -> u8 {
    *inner(&x).await
}

/// Its `poll` needs 64-bit pointers, and its `drop` doesn't.
pub async fn below_zero() -> isize {
    pause().await;
    -1
}

/// It has no drop, so it needs nothing of `T`.
#[linear]
pub async fn pass_later<T>(value: T) -> T
    ensures { result ≡ value }
{
    pause().await;
    value
}

pub async fn forward<F: Future + Drop>(future: F) -> F::Output {
    future.await
}

/// A late poll of `future` counts as a panic of its bound.
#[total]
pub async fn always_forwards<F: Future + Drop>(future: F) -> F::Output {
    future.await
}

/// Its clause needn't mention a late poll.
pub async fn insist(is_wrong: bool)
    panics_only_if { is_wrong ≡ true }
{
    if is_wrong {
        panic!();
    }
}

/// A written future says for itself when a poll is late.
#[derive(Drop)]
struct Once {
    is_spent: bool,
}

impl<level l> Future<l> for Once logic l {
    type Output = ();

    ghost reaches = { λ _ now result. Lift {0, l} (result ≡ Poll.Pending → now.is_spent ≡ false) };

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()>
        panics_only_if { self.old.is_spent ≡ true }
    {
        if self.is_spent {
            panic!();
        }
        self.is_spent = true;
        Poll::Ready(())
    }

    #[total]
    fn finish(pin self) {}
}

#[never_panics]
pub async fn never_late() {
    Once { is_spent: false }.await;
}

/// Only its `poll` has the literal, which needs 64-bit pointers.
pub async fn largest() -> usize {
    usize::MAX
}

pub trait Source<level m> {
    fn next(&self) -> u8;
}

/// The two locals share a field, though their levels differ.
pub async fn takes_turns<level m>(first: &dyn Source<0>, second: &dyn Source<m>) -> u8 {
    let earlier = first;
    pause().await;
    let (byte, later) = (earlier.next(), second);
    pause().await;
    byte ^ later.next()
}

/// It has to keep the linear field, though the loop never mentions that.
#[linear]
pub async fn first_or_never<T>(is_wanted: bool, pair: (T, u8)) -> T {
    if is_wanted {
        return pair.0;
    }
    loop {
        pause().await;
    }
}
