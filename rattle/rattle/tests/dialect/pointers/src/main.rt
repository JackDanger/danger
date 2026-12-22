// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers, with no proof written.

#![dialect(Rust)]

struct Stage {
    step: fn(u8) -> u8,
}

impl Stage {
    fn new(step: fn(u8) -> u8) -> Stage {
        Stage { step }
    }
}

fn next(n: u8) -> u8 {
    n + 1
}

fn double(n: u8) -> u8 {
    n * 2
}

fn pick(is_fast: bool) -> Option<fn(u8) -> u8> {
    Some(if is_fast { double } else { next })
}

fn twice<T>(step: fn(T) -> T, value: T) -> T {
    step(step(value))
}

fn then(first: fn(u8) -> u8, second: fn(u8) -> u8) -> impl Fn(u8) -> u8 {
    move |n| second(first(n))
}

fn in_turn(steps: &[fn(u8) -> u8]) -> u8 {
    steps.iter().fold(0, |n, step| step(n))
}

fn main() -> u8 {
    let stage = Stage::new(next);
    let value = twice(stage.step, then(next, double)(in_turn(&[double])));

    match pick(true).map(|step| step(value)) {
        Some(8) => 0,
        _ => 1,
    }
}
