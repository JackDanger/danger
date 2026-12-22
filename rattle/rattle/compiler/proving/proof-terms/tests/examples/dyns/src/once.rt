// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calling a `Box<dyn FnOnce>` empties the box, and then frees it.

pub fn run(task: Box<dyn FnOnce(&u8) -> u8 + Drop + Unconditional>) -> u8 {
    task(&1)
}

pub fn run_own(owned: Box<u8>) -> u8 {
    run(Box::new(move |other: &u8| Box::into_inner(owned) ^ *other))
}

pub fn run_any(task: Box<dyn FnOnce(u8) -> u8>) -> u8
    requires { dyn-FnOnce.pre task 1 }
    ensures { dyn-FnOnce.post task 1 result }
{
    task(1)
}
