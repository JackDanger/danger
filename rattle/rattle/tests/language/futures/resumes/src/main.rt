// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future with many places to resume. This exits with 0 if it passes each in turn.

use core::future::Future;
use core::task::{Context, Poll, Waker};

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

async fn append(digits: u32, digit: u32) -> u32 {
    Pause { is_over: false }.await;
    digits * 10 + digit
}

async fn many_pauses() -> u32 {
    let digits = append(0, 1).await;
    let digits = append(digits, 2).await;
    let digits = append(digits, 3).await;
    let digits = append(digits, 4).await;
    let digits = append(digits, 5).await;
    let digits = append(digits, 6).await;
    append(digits, 7).await
}

fn run<F: Future<Output = u32> + Drop>(mut future: F) -> (u32, u32) {
    let mut context = Context::from_waker(Waker::noop());
    let mut polls = 1;
    loop {
        if let Poll::Ready(digits) = F::poll(&pin mut future, &mut context) {
            return (digits, polls);
        }
        polls += 1;
    }
}

fn main() -> u8 {
    if run(many_pauses()) == (1234567, 8) {
        0
    } else {
        1
    }
}
