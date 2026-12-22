// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dropping a future cancels it, and its `canceled` clause says what holds then.

#![total]

use core::future::Future;
use core::task::{Context, Poll, Waker};

/// Is pending once, and then ready.
#[derive(Drop)]
struct Pause {
    is_over: bool,
}

impl Future for Pause {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if self.is_over {
            return Poll::Ready(());
        }
        self.is_over = true;
        Poll::Pending
    }

    fn finish(pin self) {}
}

/// Takes the next ticket. Canceling it takes none.
async fn take_ticket(next: &mut u8) -> u8
    requires { next.old < 255 }
    ensures { (result ≡ next.old) × (next.new ≡ next.old + 1) }
    canceled { next.new ≡ next.old }
{
    Pause { is_over: false }.await;

    *next += 1;
    *next - 1
}

/// Takes two tickets or none. The future points into itself, since `take_ticket` borrows `copy`.
async fn take_two(next: &mut u8) -> u8
    requires { next.old < 100 }
    ensures { (result ≡ 2 * next.old + 1) × (next.new ≡ next.old + 2) }
    canceled { next.new ≡ next.old }
{
    let mut copy = *next;
    let first = take_ticket(&mut copy).await;
    let second = take_ticket(&mut copy).await;

    *next = copy;
    first + second
}

/// Polls the future at most `polls` times, and then cancels it.
fn run_for<F: Future + Drop>(mut polls: u32, mut future: F) -> Option<F::Output>
    requires { F-Future.reaches future future Poll.Pending }
    ensures { (last : F) × F-Future.reaches future last (specs.as_poll result) × F-Drop.dropped last }
    total_if { specs.EveryCallEnds F-Future F-Drop this-call future }
    panics_only_if { specs.SomeCallPanics F-Future F-Drop this-call future }
{
    let mut context = Context::from_waker(Waker::noop());

    while polls > 0 {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return Some(output);
        }
        polls -= 1;
    }
    None
}

/// Whether the future finishes isn't in its contract, so this holds either way.
fn is_all_or_nothing(polls: u32) -> bool
    ensures { result ≡ true }
{
    let mut next = 10;
    match run_for(polls, take_two(&mut next)) {
        Some(sum) => sum == 21 && next == 12,
        None => next == 10,
    }
}

#[total]
fn main() -> u8
    ensures { result ≡ 0 }
{
    // The first is canceled between its two tickets, and the second finishes.
    if is_all_or_nothing(2) && is_all_or_nothing(3) { 0 } else { 1 }
}
