// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing follows these `await`s but their cancellation.

use core::future::Future;
use core::task::{Context, Poll};

#[derive(Drop)]
struct Lasting<'a>(&'a u8);

impl Future for Lasting<'static> {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        Poll::Pending
    }

    fn finish(pin self) {}
}

struct Guard<'a, T>(&'a T);

impl<T> Drop for Guard<'_, T> {
    fn drop(&mut self) {}
}

struct Linear;

async fn pause() {}

async fn too_short() {
    let byte = 1;
    Lasting(&byte).await;
    loop {}
}

async fn still_borrowed() {
    let future = pause();
    let _guard = Guard(&future);
    future.await;
    loop {}
}

async fn loses_a_linear_value() {
    let it = Linear;
    pause().await;
    let Linear = it;
}

async fn twice() {
    let future = pause();
    pause().await;
    future.await;
    future.await;
}
