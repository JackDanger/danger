// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sleeping until a word changes.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicU32, Ordering};
use core::time::Duration;
use crate::intrinsics;
use crate::time::Instant;

pub(crate) const fn zero() -> AtomicU32 {
    AtomicU32::new(0)
}

/// Sleeps unless the word has another value by now. It may wake for no reason.
#[partial]
pub(crate) fn wait(word: &AtomicU32, expected: u32)
    panics_only_if { ⊥ }
{
    unsafe { intrinsics::wait(&raw const *word as *const UnsafeCell<u32> as *const u32, expected) }
}

pub(crate) fn wake_all(word: &AtomicU32) {
    intrinsics::wake_all(&raw const *word as *const UnsafeCell<u32> as *const u32)
}

/// It may pick any sleeper, so it pays no debt.
pub(crate) fn wake_one(word: &AtomicU32) {
    intrinsics::wake(&raw const *word as *const UnsafeCell<u32> as *const u32, 1)
}

/// Like `wait`, for at most this long.
fn timed_wait(word: &AtomicU32, expected: u32, nanoseconds: u64) {
    unsafe { intrinsics::timed_wait(&raw const *word as *const UnsafeCell<u32> as *const u32, expected, nanoseconds) }
}

/// It may wake early, and doesn't yield if the timeout is zero.
pub(crate) fn wait_at_most(word: &AtomicU32, expected: u32, timeout: Duration) {
    let nanoseconds = timeout.as_secs().saturating_mul(1_000_000_000).saturating_add(timeout.subsec_nanos() as u64);
    if nanoseconds != 0 {
        timed_wait(word, expected, nanoseconds);
    }
}

/// Waits for the word to have another value, and returns whether it did in time. Only the clock can tell a timeout
/// from waking early.
#[partial]
#[unconfined]
pub(crate) fn wait_timeout(word: &AtomicU32, expected: u32, timeout: Duration) -> bool {
    let start = Instant::now();
    wait_at_most(word, expected, timeout);
    while word.load(Ordering::Acquire) == expected {
        let left = timeout.saturating_sub(start.elapsed());
        if left.is_zero() {
            return false;
        }
        wait_at_most(word, expected, left);
    }
    true
}

/// A wait with no time at all only lets other threads run.
pub(crate) fn yield_now() {
    timed_wait(&zero(), 0, 0)
}
