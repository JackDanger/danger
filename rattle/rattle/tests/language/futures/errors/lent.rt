// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::future::Future;

// The future of a call holds what was lent to that call.
async fn kept_too_long() -> u8 {
    let peek = async |dial: &u8| *dial;
    let pending = {
        let dial = 3u8;
        peek(&dial)
    };
    pending.await
}

// One type for all results can't name the borrow of each call.
fn schedule<W: Future<Output = u8> + Drop, F: Fn(&u8) -> W + Drop>(job: F) {}

fn unnamed_borrow() {
    schedule(async |dial: &u8| *dial);
}

// Nor can the output.
async fn handed_back() -> u8 {
    let same = async |dial: &u8| dial;
    let dial = 3u8;
    *same(&dial).await
}
