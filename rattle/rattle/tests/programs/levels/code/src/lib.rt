// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers, `dyn` and futures at a further level.

use core::marker::Unconditional;

pub fn call<level m>(step: fn<m>(u8) -> u8, x: u8) -> u8
    requires { step-fn.pre step x }
    ensures { step-fn.post step x result }
{
    step(x)
}

fn once<level m, F: FnOnce<m>(u8) -> u8>(step: F, x: u8) -> u8
    requires { F-FnOnce.pre step x }
    ensures { F-FnOnce.post step x result }
{
    step(x)
}

fn changing<level m, F: FnMut<m>(u8) -> u8>(step: &mut F, x: u8) -> u8
    requires { F-FnMut.pre step.old x }
    ensures { F-FnMut.post step.old x result step.new }
{
    step(x)
}

pub fn as_once<level m>(step: fn<m>(u8) -> u8, x: u8) -> u8
    requires { step-fn.pre step x }
    ensures { step-fn.post step x result }
{
    once::<m, _>(step, x)
}

pub fn as_mut<level m>(mut step: fn<m>(u8) -> u8, x: u8) -> u8
    requires { step-fn.pre step x }
    ensures { step-fn.post step x result }
{
    changing::<m, _>(&mut step, x)
}

fn ignore(_x: u8) {}

pub fn behind_dyn<level m>() {
    let mut step: fn<m>(u8) = ignore;
    let any: &mut (dyn FnMut<m>(u8) + Unconditional) = &mut step;
    any(1);
}

/// What it owns depends on the level of its fields.
pub struct Handlers<level m> {
    pub pointer: fn<m>(u8),
    pub object: Box<dyn Fn<m>(u8) + Drop + Unconditional>,
}

pub fn handle<level m>(handlers: &Handlers<m>) {
    let pointer = handlers.pointer;
    pointer(1);
    (handlers.object)(2);
}

pub fn two_levels<level m>(first: &Handlers<m>, second: &Handlers<0>) {
    let (one, other) = (first.pointer, second.pointer);
    one(1);
    other(2);
}

pub async fn later<level m, F: FnOnce<m>(u8) -> u8 + Drop>(step: F, x: u8) -> u8
    requires { F-FnOnce.pre step x }
    ensures { F-FnOnce.post step x result }
{
    step(x)
}
