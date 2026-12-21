// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small machine with its proof: it counts to `n` by `n` nested calls.

#![targets("x86_64-linux")]
#![total(derives)]
#![dialect(Rust)]

ghost { from Rattle.stack.specs.Machine use borrowed, lifted };
ghost { from Rattle.stack_tests.specs.Counting use counting };

use stack::{Machine, Step, run_total};

#[cfg(test)]
mod tests;

#[derive(Drop)]
struct Counter<'a> {
    has_seen_zero: &'a mut bool,
}

impl<'a> Machine<u32> for Counter<'a> {
    type Frame = ();

    type Value = u32;

    ghost contract = {
        borrowed (λ it. it.has_seen_zero.old) (λ it. it.has_seen_zero.new) (lifted counting)
    };

    ghost measure = {
        record { IsKept = ⊤; state = λ _. 0; task = λ n. 2 * n + 1; frame = λ _. 1 }
    };

    #[total]
    fn start(&mut self, task: u32) -> Step<u32, (), u32> {
        if task == 0 {
            *self.has_seen_zero = true;
            return Step::Done(0);
        }
        Step::Call(task - 1, ())
    }

    #[total]
    fn resume(&mut self, frame: (), value: u32) -> Step<u32, (), u32> {
        Step::Done(value + 1)
    }
}

pub fn count(n: u32, has_seen_zero: &mut bool) -> u32
    ensures value { result ≡ n }
    ensures seen { has_seen_zero.new ≡ true }
{
    run_total(&mut Counter { has_seen_zero }, n)
}
