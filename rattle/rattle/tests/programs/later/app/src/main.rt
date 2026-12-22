// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs another crate's generic futures, and knows nothing of their frames.

use core::future::Future;
use core::task::{Context, Poll, Waker};
use delays::{delayed, second};

fn run<F: Future + Drop>(mut future: F) -> F::Output
    requires { F-Future.reaches future future Poll.Pending }
    ensures { (last : F) × F-Future.reaches future last (Poll.Ready result) }
{
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return output;
        }
    }
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    run(delayed(second(1, 42)))
}
