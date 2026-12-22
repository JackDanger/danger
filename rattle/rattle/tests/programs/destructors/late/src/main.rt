// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A destructor uses its own thread local. That can't be proved, and it aborts.

use access::thread_local;
use std::thread;

struct Again;

impl Drop for Again {
    fn drop(&mut self) {
        AGAIN.replace(None);
    }
}

thread_local! {
    static AGAIN: Option<Again> = None;
}

fn main() {
    thread::join(|| AGAIN.replace(Some(Again)), || {});
}
