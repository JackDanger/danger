// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion 700 deep fits the stack, with a buffer of 4 KB in a loop that awaits.

use core::future::Future;
use core::task::{Context, Poll, Waker};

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

fn run<F: Future + Drop>(mut future: F) -> F::Output {
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return output;
        }
    }
}

async fn produce<T: Copy>(seed: T, left: u32) -> u64 {
    let (mut sum, mut round) = (0u64, 0u8);
    while round < 2 {
        Pause(false).await;
        let mut buffer = [round; 4096];
        buffer[sum as usize % 4096] = 3;
        sum ^= buffer[9] as u64;
        if round == 1 && left > 0 {
            sum ^= descend(seed, left - 1);
        }
        round += 1;
    }
    sum
}

fn descend<T: Copy>(seed: T, left: u32) -> u64 {
    run(produce(seed, left))
}

fn main() -> u8 {
    (descend(7u64, 700) > 255) as u8
}
