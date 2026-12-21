// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Future` acts as the real one does. This exits with 0, or with the number of the case that failed.

use core::future::Future;
use core::task::{Context, Poll, Waker};
use tasks::{both, later, locate};

/// Dropping one appends its digit to a log.
struct Loud(*mut u64, u64);

impl Drop for Loud {
    fn drop(&mut self) {
        let &mut Loud(log, digit) = self;
        unsafe { *log = *log * 10 + digit };
    }
}

/// Polls the future at most `polls` times, and then drops it.
fn run<F: Future + Drop>(mut polls: u32, mut future: F) -> Option<F::Output> {
    let mut context = Context::from_waker(Waker::noop());
    while polls > 0 {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return Some(output);
        }
        polls -= 1;
    }
    None
}

fn hide<F: Future + Drop>(future: F) -> impl Future<Output = F::Output> + Drop {
    future
}

fn hidden_output() -> impl Future<Output = impl Into<u8> + Drop> + Drop {
    later(1u8)
}

async fn sum() -> u8 {
    hidden_output().await.into() + hide(hide(later(2u8))).await
}

fn stays_in_place() -> bool {
    let mut addresses = [0; 2];
    run(2, hide(locate(1u8, &mut addresses)));
    addresses[0] != 0 && addresses[0] == addresses[1]
}

fn log_after(polls: u32, is_hidden: bool) -> u64 {
    let mut digits = 0;
    let log = &raw mut digits;
    let future = both(later(Loud(log, 1)), later(Loud(log, 2)));
    if is_hidden {
        run(polls, hide(future));
    } else {
        run(polls, future);
    }
    digits
}

fn main() -> u8 {
    if run(3, sum()) != Some(3) {
        return 1;
    } else if !stays_in_place() {
        return 2;
    }
    for polls in 0..3 {
        if log_after(polls, true) != log_after(polls, false) {
            return 3;
        }
    }
    0
}
