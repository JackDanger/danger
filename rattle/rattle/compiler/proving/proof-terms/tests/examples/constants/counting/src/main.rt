// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Borrows another crate's statics that hold a cell.

#![dialect(Rust)]

use counters::{CALLS, ERRORS, LOG};
use std::sync::atomic::Ordering;

fn main() -> u8 {
    LOG.lock().unwrap().push('a');
    ERRORS.add();
    CALLS.fetch_add(1, Ordering::Relaxed);
    CALLS.load(Ordering::Relaxed) as u8
}
