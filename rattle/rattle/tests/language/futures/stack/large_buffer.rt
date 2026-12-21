// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A buffer of 1 MB in three loops that await fits the stack.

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

async fn fill<T: Copy>(_seed: T) -> u64 {
    let (mut sum, mut outer) = (0u64, 0u8);
    while outer < 2 {
        Pause(false).await;
        let mut middle = 0u8;
        while middle < 2 {
            Pause(false).await;
            let mut inner = 0u8;
            while inner < 2 {
                Pause(false).await;
                let mut buffer = [outer; 1048576];
                buffer[sum as usize % 1048576] = 3;
                sum ^= buffer[9] as u64;
                inner += 1;
            }
            middle += 1;
        }
        outer += 1;
    }
    sum
}

/// It is not generic.
async fn fill_plain() -> u64 {
    let (mut sum, mut outer) = (0u64, 0u8);
    while outer < 2 {
        Pause(false).await;
        let mut middle = 0u8;
        while middle < 2 {
            Pause(false).await;
            let mut inner = 0u8;
            while inner < 2 {
                Pause(false).await;
                let mut buffer = [outer; 1048576];
                buffer[sum as usize % 1048576] = 3;
                sum ^= buffer[9] as u64;
                inner += 1;
            }
            middle += 1;
        }
        outer += 1;
    }
    sum
}

/// Only its argument makes the buffer large.
async fn fill_with<T: Copy + Into<u64>>(seed: T) -> u64 {
    let (mut sum, mut outer) = (0u64, 0u8);
    while outer < 2 {
        Pause(false).await;
        let mut middle = 0u8;
        while middle < 2 {
            Pause(false).await;
            let mut inner = 0u8;
            while inner < 2 {
                Pause(false).await;
                let mut buffer = [seed; 131072];
                buffer[sum as usize % 131072] = seed;
                sum ^= buffer[9].into();
                inner += 1;
            }
            middle += 1;
        }
        outer += 1;
    }
    sum
}

fn main() -> u8 {
    let sum = run(fill(7u64)) ^ run(fill_plain()) ^ run(fill_with(7u64));
    (sum > 255) as u8
}
