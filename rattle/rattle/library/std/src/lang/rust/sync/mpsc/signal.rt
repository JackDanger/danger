// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::hint::spin_loop;
use core::sync::atomic::AtomicU32;
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use core::time::Duration;
use crate::sync::futex;

const ASLEEP: u32 = 1;

/// How often a waiter looks before it sleeps. It waits longer after the first looks, since a look
/// slows the thread that it waits for.
const LOOKS: u32 = 40;

const MOST_PAUSES: u32 = 8;

/// Counts notices for one waiter. The count is above the bit `ASLEEP`, and wraps around.
#[derive(Drop)]
pub(super) struct Signal(AtomicU32);

impl Signal {
    pub(super) fn new() -> Signal {
        Signal(AtomicU32::new(0))
    }

    pub(super) fn count(&self) -> u32 {
        self.0.load(Acquire) & !ASLEEP
    }

    /// Call it on one thread at a time. If it returns `true`, the caller has to `wake` the waiter.
    pub(super) fn advance(&self) -> bool {
        self.0.swap(self.count().wrapping_add(2), AcqRel) & ASLEEP != 0
    }

    pub(super) fn wake(&self) {
        futex::wake_all(&self.0);
    }

    /// Waits until the count isn't `seen`.
    #[partial]
    pub(super) fn wait(&self, seen: u32) {
        while self.has_to_sleep(seen) {
            futex::wait(&self.0, seen | ASLEEP);
        }
    }

    #[partial]
    #[unconfined]
    pub(super) fn wait_timeout(&self, seen: u32, timeout: Duration) {
        if self.has_to_sleep(seen) {
            futex::wait_timeout(&self.0, seen | ASLEEP, timeout);
        }
    }

    /// Spins, and sets `ASLEEP` if no notice came meanwhile.
    #[partial]
    fn has_to_sleep(&self, seen: u32) -> bool {
        let mut pauses = 1u32;
        for _ in 0..LOOKS {
            if self.count() != seen {
                return false;
            }
            for _ in 0..pauses {
                spin_loop();
            }
            pauses = pauses.wrapping_mul(2).min(MOST_PAUSES);
        }
        match self.0.compare_exchange(seen, seen | ASLEEP, AcqRel, Acquire) {
            Ok(_) => true,
            Err(found) => found == seen | ASLEEP,
        }
    }
}
