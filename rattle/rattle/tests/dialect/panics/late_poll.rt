// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::future::{Future, ready};
use core::task::{Context, Waker};

fn main() -> u8 {
    let mut future = ready(());
    let mut context = Context::from_waker(Waker::noop());
    let _ = future.poll(&mut context);
    let _ = future.poll(&mut context);
    0
}
