// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread remembers whether it has been here before.

#![total]

use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

#[derive(Drop)]
struct Visits {
    first_answer: u8,
    is_seen: AtomicU32,
}

#[thread_local]
static VISITS: Visits;

fn note(visits: &Visits) -> u8
    requires { visits.now.first_answer ≡ 0 }
    ensures { result ≤ 1 }
{
    if visits.is_seen.swap(1, Ordering::Relaxed) == 0 { visits.first_answer } else { 1 }
}

/// It gives 0 the first time that a thread calls it, and 1 after that.
fn visit() -> u8
    ensures { result ≤ 1 }
{
    note(unsafe { &VISITS })
}

fn main() -> u8
    ensures { result ≤ 47 }
{
    let first = visit();
    let (elsewhere, again) = thread::join(
        || ensures { result ≤ 1 } { visit() },
        || ensures { result ≤ 1 } { visit() },
    );
    40 + 4 * first + 2 * again + elsewhere
}
