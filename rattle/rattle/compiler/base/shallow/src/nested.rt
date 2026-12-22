// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.shallow.specs.Levels use Descends, Levels };
ghost { from Rattle.stack.specs.Machine use CanResume, Contract, Goes, GoesOn, no_contract };

use crate::FixedStack;
use stack::Step;

/// Like `stack::Machine`, for a computation in which each call goes down a level.
pub trait Nested<level l, Task>
where
    l >= 1,
    logic l
{
    type Frame: Copy;

    type Value;

    ghost contract: { Contract {1} Self Task Self-Frame Self-Value } = { no_contract };

    ghost levels: { Levels Task Self-Frame };

    fn start(&mut self, task: Task) -> Step<Task, Self::Frame, Self::Value>
        requires { contract.Pre self.old task }
        ensures goes { Goes contract self.old task self.new result }
        ensures descends { Descends levels (levels.task task) levels.width result };

    fn resume(
        &mut self,
        frame: Self::Frame,
        value: Self::Value,
    ) -> Step<Task, Self::Frame, Self::Value>
        requires { CanResume contract frame self.old value }
        ensures goes { GoesOn contract frame self.old value self.new result }
        ensures descends { Descends levels (levels.frame frame) (levels.calls frame) result };
}

#[inline]
pub fn run<Task, M: Nested<Task>, const N: usize>(
    machine: &mut M,
    task: Task,
    mut frames: FixedStack<M::Frame, N>,
) -> M::Value
    requires ready { M-Nested.contract.Pre machine.old task }
    requires fits { M-Nested.levels.task task ≤ N }
    requires empty { frames ≡ [] }
    ensures { M-Nested.contract.Post machine.old task machine.new result }
{
    let mut next = task;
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
