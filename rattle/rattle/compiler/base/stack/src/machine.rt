// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost {
  from Rattle.stack.specs.Machine use
    CanResume, Contract, Goes, GoesOn, Measure, Shrinks, no_contract, no_measure
};

use crate::{Stack, Step};

/// A recursive computation, split into steps at its calls. A task is a call's arguments, and a frame
/// is what the caller keeps until the call ends.
pub trait Machine<level l, Task>
where
    l >= 1,
    logic l
{
    type Frame: Drop<l>;

    type Value;

    ghost contract: { Contract {1} Self Task Self-Frame Self-Value } = { no_contract };

    ghost measure: { Measure Self Task Self-Frame } = { no_measure };

    fn start(&mut self, task: Task) -> Step<Task, Self::Frame, Self::Value>
        requires { contract.Pre self.old task }
        ensures goes { Goes contract self.old task self.new result }
        ensures shrinks { Shrinks measure self.old (measure.task task) self.new result };

    fn resume(
        &mut self,
        frame: Self::Frame,
        value: Self::Value,
    ) -> Step<Task, Self::Frame, Self::Value>
        requires { CanResume contract frame self.old value }
        ensures goes { GoesOn contract frame self.old value self.new result }
        ensures shrinks { Shrinks measure self.old (measure.frame frame) self.new result };
}

// Each step is matched where it is made, so that it isn't copied.
#[inline]
#[partial]
pub fn run<Task, M: Machine<Task>>(machine: &mut M, task: Task) -> M::Value
    requires { M-Machine.contract.Pre machine.old task }
    ensures { M-Machine.contract.Post machine.old task machine.new result }
{
    let (mut frames, mut next) = (Stack::new(), task);
    'tasks: loop {
        let mut value = match machine.start(next) {
            Step::Done(value) => value,
            Step::Tail(other) => {
                next = other;
                continue;
            }
            Step::Call(inner, frame) => {
                frames.push(frame);
                next = inner;
                continue;
            }
        };
        next = 'values: loop {
            let Some(waiting) = frames.pop() else {
                frames.destroy_empty();
                return value;
            };
            match machine.resume(waiting, value) {
                Step::Done(outer) => value = outer,
                Step::Tail(other) => break other,
                Step::Call(inner, frame) => {
                    frames.push(frame);
                    break inner;
                }
            }
        };
    }
}

/// Like `run`, for a machine whose measure shows that it ends. A proof picks `most`, any number
/// that the measure starts within.
#[inline]
pub fn run_total<Task, M: Machine<Task>>(machine: &mut M, task: Task) -> M::Value
    ghost most: { ℕ }
    requires ready { M-Machine.contract.Pre machine.old task }
    requires ends { M-Machine.measure.IsKept }
    requires within { M-Machine.measure.task task + M-Machine.measure.state machine.old ≤ most }
    ensures { M-Machine.contract.Post machine.old task machine.new result }
{
    let (mut frames, mut next) = (Stack::new(), task);
    'tasks: loop {
        let mut value = match machine.start(next) {
            Step::Done(value) => value,
            Step::Tail(other) => {
                next = other;
                continue;
            }
            Step::Call(inner, frame) => {
                frames.push(frame);
                next = inner;
                continue;
            }
        };
        next = 'values: loop {
            let Some(waiting) = frames.pop() else {
                frames.destroy_empty();
                return value;
            };
            match machine.resume(waiting, value) {
                Step::Done(outer) => value = outer,
                Step::Tail(other) => break other,
                Step::Call(inner, frame) => {
                    frames.push(frame);
                    break inner;
                }
            }
        };
    }
}
