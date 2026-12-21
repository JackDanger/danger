// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing can move what a pinned box or a `&pin mut dyn` points to. Each function is refused.

#![dialect(Rust)]

use std::alloc::Allocator;
use std::pin::Pin;

trait Job {
    fn step(&pin mut self) -> &u8;
    fn reset(&mut self);
}

struct Fixed;

impl !Unpin for Fixed {}

fn moves_out(mut boxed: Pin<Box<Fixed>>) -> Fixed {
    *boxed.as_mut()
}

fn swaps(mut boxed: Pin<Box<Fixed>>) {
    std::mem::swap(&mut *boxed.as_mut(), &mut Fixed);
}

fn unpins_box(boxed: Pin<Box<dyn Job>>) -> Box<dyn Job> {
    boxed
}

fn unpins<'a>(job: &'a pin mut dyn Job) -> &'a mut dyn Job {
    &mut *job
}

fn calls_unpinned(job: &pin mut dyn Job) {
    job.reset();
}

fn pins<'a>(job: &'a mut dyn Job) -> &'a pin mut dyn Job {
    &pin mut *job
}

fn calls_pinned(mut job: Box<dyn Job>) {
    job.step();
}

fn lends_twice(job: &pin mut dyn Job) -> u8 {
    let first = job.step();
    job.step();
    *first
}

fn in_an_arena<A: Allocator>(boxed: Box<Fixed, A>) {
    Box::into_pin(boxed);
}

trait Ends {
    fn end(pin self);
}

fn ends_what_is_lent(lent: &mut dyn Ends) {
    Ends::end(lent);
}
