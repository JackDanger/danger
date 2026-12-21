// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` is `Send` when the type that it hides is.

use std::cell::Cell;
use std::future::Future;

fn sent<T: Send + Drop>(_: T) {}

fn above(limit: u8) -> impl Drop + Fn(u8) -> bool {
    move |it| it > limit
}

fn counter() -> impl Drop {
    Cell::new(0u8)
}

#[derive(Drop)]
struct Both<T, U: 'static>(T, &'static U);

fn beside<T: Drop, U: Drop + 'static>(owned: T, borrowed: &'static U) -> impl Drop {
    Both(owned, borrowed)
}

fn nested() -> impl Drop {
    (above(1), counter())
}

/// Its bound makes it `Send`, and it is `Sync` if `T` is.
fn listed<T: Send + Drop>(it: T) -> impl Send + Drop {
    Some(it)
}

async fn pause() {}

fn later() -> impl Future<Output = ()> + Drop {
    pause()
}

fn promised() -> impl Future<Output = ()> + Send + Drop {
    pause()
}

async fn awaits_both() {
    promised().await;
    later().await;
}

pub fn each<T: Send + Drop>(it: T, byte: &'static u8) {
    sent(above(1));
    sent(nested());
    sent(beside(it, byte));
    sent(listed(counter()));
    sent(later());
    sent(awaits_both());
}
