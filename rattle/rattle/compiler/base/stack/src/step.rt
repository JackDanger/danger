// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

/// What a task does next.
#[derive(Drop)]
pub enum Step<Task, Frame, Value> {
    /// Ends with this value.
    Done(Value),
    /// Ends with this task's value.
    Tail(Task),
    /// Runs this task, and then resumes the frame with its value.
    Call(Task, Frame),
}

impl<Task, Frame, Value, Error> Step<Task, Frame, Result<Value, Error>> {
    ghost { from Rattle.stack.specs.Machine use or_error };

    /// An error ends the task, so that a function that makes a step can use `?`.
    #[inline(always)]
    pub fn or_error(step: Result<Self, Error>) -> Self
        ensures { result ≡ or_error step }
    {
        match step {
            Ok(step) => step,
            Err(error) => Step::Done(Err(error)),
        }
    }
}

impl<Task, Frame, Value> Step<Task, Frame, Option<Value>> {
    ghost { from Rattle.stack.specs.Machine use or_none };

    #[inline(always)]
    pub fn or_none(step: Option<Self>) -> Self
        ensures { result ≡ or_none step }
    {
        match step {
            Some(step) => step,
            None => Step::Done(None),
        }
    }
}
