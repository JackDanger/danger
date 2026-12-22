// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This future holds itself by way of an associated type.

use core::future::Future;

trait Make {
    type Made: Future<Output = ()> + Drop;

    fn make(self) -> Self::Made;
}

#[derive(Drop)]
struct Lazy<F>(F);

impl<A: Future<Output = ()> + Drop, F: FnOnce() -> A> Make for Lazy<F> {
    type Made = A;

    fn make(self) -> A {
        let Lazy(function) = self;
        function()
    }
}

async fn make_and_await<M: Make + Drop>(maker: M) {
    maker.make().await
}

async fn forever<T: Drop>(value: T) {
    make_and_await(Lazy(move || forever(value))).await
}

fn start<T: Drop>(value: T) {
    drop(forever(value));
}

fn main() -> u8 {
    start(1u8);
    0
}
