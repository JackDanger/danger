// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `async fn`s.

use crate::{Counter, make, spend};

pub async fn pause() {}

pub async fn bump(counter: &mut &mut dyn Counter) {
    pause().await;
    counter.bump();
}

pub async fn copy_flag(flag: bool) -> bool
    ensures { result ≡ flag }
{
    let mut kept = false;
    'copy: {
        kept = flag;
    }
    pause().await;
    kept
}

/// A ticket lasts only until the next `await`.
pub async fn between_awaits<T: Drop>(item: T, flag: bool) {
    pause().await;
    make();
    let mut kept = false;
    'copy: {
        kept = flag;
    }
    spend();

    make();
    while kept {
        pause().await;
        kept = false;
    }
}
