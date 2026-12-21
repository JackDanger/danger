// Modified by Anthropic, 2026-12-14

//! Parking a thread on a futex.

use core::sync::atomic::AtomicU32;
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use core::time::Duration;
use crate::sync::futex;

/// Only its own thread parks on it.
#[derive(Drop)]
pub(crate) struct Token(AtomicU32);

// The token's states. Parking subtracts 1.
const NOTIFIED: u32 = 1;
const EMPTY: u32 = 0;
const PARKED: u32 = !0;

impl Token {
    #[inline]
    pub(crate) fn new() -> Token {
        Token(AtomicU32::new(EMPTY))
    }

    #[inline]
    pub(crate) fn unpark(&self) {
        if self.0.swap(NOTIFIED, AcqRel) == PARKED {
            futex::wake_all(&self.0);
        }
    }

    #[inline]
    #[partial]
    pub(crate) fn park(&self)
        panics_only_if { ⊥ }
    {
        if self.0.fetch_sub(1, AcqRel) == NOTIFIED {
            return;
        }
        while self.0.compare_exchange(NOTIFIED, EMPTY, AcqRel, Acquire).is_err() {
            futex::wait(&self.0, PARKED);
        }
    }

    #[inline]
    pub(crate) fn park_timeout(&self, timeout: Duration) {
        if self.0.fetch_sub(1, AcqRel) != NOTIFIED {
            futex::wait_at_most(&self.0, PARKED, timeout);
            self.0.swap(EMPTY, AcqRel);
        }
    }
}
