// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of a task that walks terms.

use crate::store::{Limits, Resource, ResourceLimitExceeded, Tables};
pub use crate::token::Lvl;
pub(crate) use crate::token::{SessionId, SessionToken};
use crate::trace::{TaskState, Trace};

pub struct Store<'v> {
    limits: Limits,
    ceiling: u64,
    steps: u64,
    held: u64,
    pub(crate) task: TaskState,
    pub(crate) met: crate::scope::Met,
    brand: std::marker::PhantomData<fn(&'v ()) -> &'v ()>,
}

impl Store<'_> {
    /// `Err` if `f` ran past a limit. Its `steps` are the task's, whoever raised it.
    pub(crate) fn run<R>(
        limits: Limits,
        f: impl for<'w> FnOnce(&mut Store<'w>) -> R,
    ) -> Result<R, ResourceLimitExceeded> {
        limits.stack.check_thread();
        let mut st = Store {
            limits,
            ceiling: limits.max_steps,
            steps: 0,
            held: 0,
            task: TaskState::default(),
            met: Default::default(),
            brand: std::marker::PhantomData,
        };
        let ran = crate::store::catch_resource_limit(|| f(&mut st));
        let steps = st.steps;
        ran.map_err(|limit| ResourceLimitExceeded { steps, ..limit })
    }

    /// What the task has read so far.
    pub fn reads(&self) -> &Trace {
        self.task.trace()
    }

    pub(crate) fn task_mut(&mut self) -> &mut TaskState {
        &mut self.task
    }

    pub(crate) fn held(&self) -> u64 {
        self.held
    }

    /// (With no word from the panic hook: whoever opened the task catches it.)
    #[cold]
    fn raise(&self, resource: Resource, limit: u64) -> ! {
        let (bytes, steps) = (self.held, self.steps);
        std::panic::resume_unwind(Box::new(ResourceLimitExceeded {
            resource,
            bytes,
            limit,
            steps,
        }))
    }
}

impl<'v> Tables<'v> for Store<'v> {
    #[inline(always)]
    fn probe_stack(&self) {
        if self.limits.stack.exhausted() {
            self.raise(Resource::Stack, self.limits.stack.bytes() as u64);
        }
    }

    #[inline(always)]
    fn step_by(&mut self, n: u64) {
        if n > self.ceiling.saturating_sub(self.steps) {
            self.raise(Resource::Steps, self.ceiling);
        }
        self.steps += n;
    }

    fn steps(&self) -> u64 {
        self.steps
    }

    fn set_step_ceiling(&mut self, to: u64) {
        self.ceiling = to.min(self.limits.max_steps);
    }

    fn holds_outside(&mut self, bytes: u64) {
        self.held = self.held.saturating_add(bytes);
        if self.held > self.limits.max_bytes {
            self.raise(Resource::StoreBytes, self.limits.max_bytes);
        }
    }
}
