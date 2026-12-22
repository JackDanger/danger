// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursion 24 deep fits the stack, with a buffer of 64 KB and a `dyn` call in three loops that
//! await.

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

trait Step {
    fn next(&self, from: u64) -> u64;
}

#[derive(Drop)]
struct Flip;

impl Step for Flip {
    fn next(&self, from: u64) -> u64 {
        from ^ 1
    }
}

async fn produce<T: Copy>(seed: T, step: &dyn Step, left: u32) -> u64 {
    let (mut sum, mut outer) = (0u64, 0u8);
    while outer < 2 {
        Pause(false).await;
        let mut middle = 0u8;
        while middle < 2 {
            Pause(false).await;
            let mut inner = 0u8;
            while inner < 2 {
                Pause(false).await;
                let mut buffer = [outer; 65536];
                buffer[sum as usize % 65536] = 3;
                sum = step.next(sum ^ buffer[9] as u64);
                if outer == 1 && middle == 1 && inner == 1 && left > 0 {
                    sum ^= descend(seed, step, left - 1);
                }
                inner += 1;
            }
            middle += 1;
        }
        outer += 1;
    }
    sum
}

fn descend<T: Copy>(seed: T, step: &dyn Step, left: u32) -> u64 {
    run(produce(seed, step, left))
}

fn main() -> u8 {
    (descend(7u64, &Flip, 24) > 255) as u8
}
