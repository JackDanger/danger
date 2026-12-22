// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Frames whose slots name an associated type.

use core::future::Future;

pub trait Source {
    type Item: Drop;

    fn take(&mut self) -> Self::Item;
}

async fn pause() {}

pub async fn both<F: Future + Drop>(first: F, second: F) -> (F::Output, F::Output)
where
    F::Output: Drop,
{
    let kept = first.await;
    (kept, second.await)
}

/// A slot names a part of a part.
pub async fn run_next<S: Source>(source: &mut S) -> <S::Item as Future>::Output
where
    S::Item: Future,
    <S::Item as Future>::Output: Drop,
{
    let kept = source.take().await;
    pause().await;
    kept
}

pub struct Ahead<S: Source> {
    source: S,
    next: S::Item,
}

/// It needs the struct's fields.
pub async fn advance<S: Source>(ahead: &mut Ahead<S>) {
    let next = ahead.source.take();
    pause().await;
    ahead.next = next;
}

pub async fn pause_twice() {
    both(pause(), pause()).await;
}

pub trait Service {
    type Reply<'a>: Future<Output = u8> + Drop
    where
        Self: 'a;

    fn call<'a>(&'a mut self) -> Self::Reply<'a>;
}

/// Its slot's type takes a lifetime.
pub async fn ask<S: Service>(service: &mut S) -> u8 {
    service.call().await
}

pub async fn ask_again<S: Service>(service: &mut S) -> u8 {
    ask(service).await;
    ask(service).await
}
