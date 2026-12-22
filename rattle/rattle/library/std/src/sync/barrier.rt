// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::sync::atomic::Ordering::{AcqRel, Acquire};
use core::sync::atomic::{AtomicU32, AtomicUsize};
use crate::fmt::{self, Debug, Formatter};
use super::futex;

/// Makes a number of threads wait for one another. It can be used again at once.
pub struct Barrier {
    threads: usize,
    /// How many calls of `wait` there have been.
    arrivals: AtomicUsize,
    /// How many rounds have ended, wrapping around.
    rounds: AtomicU32,
}

impl Barrier {
    pub const fn new(threads: usize) -> Barrier {
        Barrier { threads, arrivals: AtomicUsize::new(0), rounds: futex::zero() }
    }

    #[partial]
    pub fn wait(&self) -> BarrierWaitResult
        panics_only_if { ⊥ }
    {
        if self.threads <= 1 {
            return BarrierWaitResult { is_leader: true };
        }

        let ticket = self.arrivals.fetch_add(1, AcqRel);
        if ticket % self.threads == self.threads - 1 {
            self.rounds.fetch_add(1, AcqRel);
            futex::wake_all(&self.rounds);
            return BarrierWaitResult { is_leader: true };
        }

        let round = (ticket / self.threads) as u32;
        loop {
            let ended = self.rounds.load(Acquire);
            if ended.wrapping_sub(round) as i32 > 0 {
                return BarrierWaitResult { is_leader: false };
            }
            futex::wait(&self.rounds, ended);
        }
    }
}

impl Debug for Barrier {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("Barrier { .. }")
    }
}

#[derive(Debug)]
pub struct BarrierWaitResult {
    is_leader: bool,
}

impl BarrierWaitResult {
    /// Whether this thread was the last of its round to arrive.
    pub fn is_leader(&self) -> bool {
        self.is_leader
    }
}
