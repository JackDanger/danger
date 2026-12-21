// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls of functions with starred clauses.

use std::thread::{self, JoinHandle};

pub fn finish(worker: JoinHandle<bool>) -> bool
    requires* { specs.will_be_true worker-model }
    ensures { result ≡ true }
{
    worker.join()
}

pub fn on_a_thread() -> bool
    ensures { result ≡ true }
{
    let worker = thread::spawn(||
        ensures { result ≡ true }
    {
        true
    });
    finish(worker)
}
