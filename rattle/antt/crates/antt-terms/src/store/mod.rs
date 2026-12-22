// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a task counts, and its limits.

mod limits;
pub use limits::*;
pub(crate) mod table;

/// The meters of a task. Past a limit they unwind with [`ResourceLimitExceeded`].
pub trait Tables<'v> {
    /// Against the floor of the thread's stack.
    fn probe_stack(&self);
    fn step(&mut self) {
        self.step_by(1);
    }
    fn step_by(&mut self, n: u64);
    fn steps(&self) -> u64;
    /// From now on the task is refused past `to` steps, or past its limit, if that is less.
    fn set_step_ceiling(&mut self, to: u64);
    /// Bytes that the caller holds on the task's behalf. They are never given back.
    fn holds_outside(&mut self, bytes: u64);
}
