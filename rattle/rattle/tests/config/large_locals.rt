// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its thread locals take about 2 MB.

mod recursion;

use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

#[derive(Drop)]
struct Large {
    bytes: [u8; 2_000_000],
    is_seen: AtomicU32,
}

#[thread_local]
static LARGE: Large;

/// Gives 0 the first time that a thread calls it, and 1 after that.
fn visit() -> u8 {
    let large = unsafe { &LARGE };
    let zero = recursion::descend(1000) + large.bytes[0] + large.bytes[1_999_999];
    zero + large.is_seen.swap(1, Ordering::Relaxed) as u8
}

fn main() -> u8 {
    let first = visit();
    let (elsewhere, again) = thread::join(|| visit(), || visit());
    4 * first + 2 * again + elsewhere
}
