// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It uses a cycle, a returned `impl Trait` and a future at levels that their crate doesn't.

use hidden::{Score, call, down, worth};

async fn low() {
    call::<0, _>(|_x: u8| {}).await;
}

async fn high() {
    call::<1, _>(|_x: u8| {}).await;
}

fn main() -> u8
    ensures { result ≡ 3 }
{
    let _futures = (low(), high());
    worth::<_, 1>(1).score() + worth::<_, 2>(2).score() + down::<1>(5)
}
