// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small nested computation: it counts the leaves of a full binary tree.

#![targets("x86_64-linux")]
#![total]
#![dialect(Rust)]

ghost { from Rattle.shallow_tests.specs.TheConstants use MAX_DEPTH };
ghost { from RattleLanguage.Options use is_some };

use shallow::{FixedStack, Nested, run};
use stack::Step;

#[cfg(test)]
mod tests;

const MAX_DEPTH: usize = 8;

#[derive(Drop)]
struct Leaves;

impl Nested<u32> for Leaves {
    /// The node's depth, and the leaves on its left once they are counted.
    type Frame = (u32, Option<u32>);

    type Value = u32;

    ghost levels = {
        record {
          task = λ depth. depth;
          frame = λ it. it.0;
          calls = λ it. cond (is_some it.1) 0 1;
          width = 2;
        }
    };

    fn start(&mut self, task: u32) -> Step<u32, (u32, Option<u32>), u32> {
        if task == 0 {
            return Step::Done(1);
        }
        Step::Call(task - 1, (task, None))
    }

    fn resume(
        &mut self,
        frame: (u32, Option<u32>),
        value: u32,
    ) -> Step<u32, (u32, Option<u32>), u32> {
        match frame {
            (depth, None) if depth > 0 => Step::Call(depth - 1, (depth, Some(value))),
            (_, None) => Step::Done(value),
            (_, Some(left)) => Step::Done(left.wrapping_add(value)),
        }
    }
}

pub fn leaves(depth: u32) -> u32
    requires { depth ≤ MAX_DEPTH }
{
    run(&mut Leaves, depth, FixedStack::<_, MAX_DEPTH>::new())
}
