// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic `async fn`s, whose frames hold a `T` or another future.

use core::future::Future;
use core::task::{Context, Poll};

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

async fn set<T: Drop>(target: &mut T, value: T)
    ensures { target.new ≡ value }
    canceled { (target.new ≡ target.old) × T-Drop.dropped value }
{
    Pause { is_over: false }.await;
    *target = value;
}

/// The future points into itself, since `set` borrows `first`.
pub async fn second<T: Drop>(mut first: T, second: T) -> T
    ensures { result ≡ second }
    canceled { T-Drop.dropped first × T-Drop.dropped second }
{
    set(&mut first, second).await;
    first
}

/// Pauses once, and then does what the other future does.
pub async fn delayed<F: Future + Drop>(future: F) -> F::Output
    requires { F-Future.reaches future future Poll.Pending }
    ensures { (last : F) × F-Future.reaches future last (Poll.Ready result) }
{
    Pause { is_over: false }.await;
    future.await
}
