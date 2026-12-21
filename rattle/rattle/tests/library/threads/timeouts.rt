// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A timed wait needs no waker, so total code may yield, or park for a while.

use std::thread;
use std::time::Duration;

fn main() {
    thread::yield_now();
    thread::park_timeout(Duration::ZERO);
    thread::park_timeout(Duration::from_millis(1));

    thread::current().unpark();
    thread::park_timeout(Duration::MAX);
}
