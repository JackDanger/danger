// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One future is spawned before it starts. Another changes threads at an `await`, while it borrows from itself.

use std::cell::Cell;
use std::future::Future;
use std::task::{Context, Poll, Waker};
use std::thread;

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

/// A `Cell` is `Send`, and isn't `Sync`.
async fn relay(value: u8) -> u8 {
    let mut cell = Cell::new(0u8);
    let lent = &mut cell;
    lent.set(1);
    Pause { is_over: false }.await;
    lent.set(2);
    value
}

fn poll_once<F: Future<Output = u8>>(future: &pin mut F) -> u8 {
    match F::poll(future, &mut Context::from_waker(Waker::noop())) {
        Poll::Ready(output) => output,
        Poll::Pending => 0,
    }
}

fn spawned() -> u8 {
    let future = relay(40);
    let child = thread::spawn(move || {
        let mut own = future;
        poll_once(&pin mut own) | poll_once(&pin mut own)
    });
    child.join()
}

fn migrated() -> u8 {
    let mut future = relay(2);
    let before = poll_once(&pin mut future);
    let pinned = &pin mut future;
    before | thread::join(move || poll_once(pinned), || ()).0
}

fn main() -> u8 {
    spawned() | migrated()
}
