// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hidden types whose markers another crate relies on.

use std::future::Future;
use std::rc::Rc;

pub async fn pause() {}

/// Its `Rc` is gone before the `await`.
pub async fn counted(value: u8) -> u8 {
    let copy = *Rc::new(value);
    pause().await;
    copy
}

pub async fn stays() -> u8 {
    let shared = Rc::new(1u8);
    pause().await;
    *shared
}

pub async fn passes<T: Drop>(value: T) -> T {
    pause().await;
    value
}

/// It holds an associated type.
pub async fn delayed<F: Future + Drop>(future: F) -> F::Output
where
    F::Output: Drop,
{
    passes(future.await).await
}

pub trait Job {
    fn run(&self) -> impl Future<Output = u8> + Drop;
}

/// It holds a generic associated type.
pub async fn run<J: Job + Drop>(job: J) -> u8 {
    job.run().await
}

pub trait Sink {
    fn take<T: Drop>(self, value: T) -> impl Future<Output = ()> + Drop;
}

#[derive(Drop)]
struct Private;

/// Its condition names a type that the interface wouldn't otherwise have.
pub async fn feeds<S: Sink + Drop>(sink: S) {
    sink.take(Private).await
}

pub fn adds(amount: u8) -> impl Fn(u8) -> u8 + Drop {
    move |value| value ^ amount
}
