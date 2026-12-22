// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call through a pointer shows the bounds that its parameters imply on the lifetimes that it picks.

use core::marker::Unconditional;

#[derive(Drop)]
pub struct Heap<'h>(&'h u8);

#[derive(Drop)]
pub struct Call<'a, 'h> {
    heap: &'a mut Heap<'h>,
}

pub struct Builtin(fn(&mut Call<'_, '_>) -> u8);

fn first(call: &mut Call<'_, '_>) -> u8 {
    *call.heap.0
}

pub static BY_NAME: Builtin = Builtin(first);

pub fn by_closure() -> Builtin {
    Builtin(|call| first(call))
}

pub fn call() -> u8 {
    let byte = 1u8;
    let mut heap = Heap(&byte);
    (BY_NAME.0)(&mut Call { heap: &mut heap })
}

fn twice<F>(run: &F, call: &mut Call<'_, '_>)
where
    F: Fn(&mut Call<'_, '_>) -> u8 + Unconditional,
{
    run(call);
    run(call);
}

pub fn as_a_closure(builtin: &Builtin, call: &mut Call<'_, '_>) {
    twice(&builtin.0, call)
}

fn inner<'a, 'b>(outer: &'a &'b u8) -> &'a u8 {
    *outer
}

pub fn shortening() -> for<'a, 'b> fn(&'a &'b u8) -> &'a u8 {
    inner
}
