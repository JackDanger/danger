// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` whose methods take it pinned.

use core::future::{Future, ready};
use core::task::{Context, Poll};

async fn pause() {}

async fn set_later(target: &mut u8, value: u8) {
    pause().await;
    *target = value;
}

pub fn borrows<'a>(target: &'a mut u8) -> impl Future<Output = ()> + Drop + 'a {
    set_later(target, 1)
}

pub fn hide<F: Future + Drop>(future: F) -> impl Future<Output = F::Output> + Drop {
    future
}

pub fn hide_linear<F: Future>(future: F) -> impl Future<Output = F::Output> {
    future
}

pub fn sendable<F: Future + Drop + Send>(future: F) -> impl Future<Output = F::Output> + Drop + Send {
    future
}

pub fn as_a_block(value: u8) -> impl Future<Output = u8> + Drop {
    async move {
        pause().await;
        value
    }
}

pub fn may_move() -> impl Future<Output = u8> + Drop + Unpin {
    ready(1)
}

fn moved<T: Unpin>(value: T) -> T {
    value
}

pub async fn awaits() -> u8 {
    let mut local = 0;
    hide(borrows(&mut local)).await;
    local ^ moved(may_move()).await
}

pub trait Stream {
    fn poll_next(&pin mut self, context: &mut Context<'_>) -> Poll<()>;

    /// Unlike an `async fn`'s, this one may panic.
    fn finish(&self);
}

#[derive(Drop)]
struct Once<F> {
    pin inner: F,
}

impl<F: Future<Output = ()>> Stream for Once<F> {
    fn poll_next(&pin mut self, context: &mut Context<'_>) -> Poll<()> {
        self.inner.poll(context)
    }

    fn finish(&self) {
        None::<()>.unwrap()
    }
}

pub fn stream() -> impl Stream + Drop {
    Once { inner: pause() }
}
