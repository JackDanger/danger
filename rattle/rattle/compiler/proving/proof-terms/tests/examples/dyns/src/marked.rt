// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that lists `Send` or `Sync` hides only a type that has it.

pub trait Job {
    fn run(&self) -> u8;
}

pub struct Tagged<T>(T, u8);

impl<T> Job for Tagged<T> {
    fn run(&self) -> u8 {
        self.1
    }
}

pub fn shared<'a, T: Job + Sync + 'a>(job: &'a T) -> &'a (dyn Job + Sync + 'a) {
    job
}

pub fn by_its_fields<'a, T: Send + 'a>(job: &'a mut Tagged<T>) -> &'a mut (dyn Job + Send + 'a) {
    job
}

fn sent<T: Send>(it: T) -> T {
    it
}

pub struct Queued<'a>(&'a (dyn Job + Sync + 'a));

pub fn send_queued<'a>(queued: Queued<'a>) -> Queued<'a> {
    sent(queued)
}

/// Its `dyn` is `Sync` without saying so.
pub trait Errand: Sync {
    fn run(&self) -> u8;
}

pub fn send_errand<'a, T: Errand + 'a>(it: &'a T) -> &'a (dyn Errand + 'a) {
    let hidden: &'a (dyn Errand + 'a) = it;
    sent(hidden)
}

pub trait Twin {
    fn twin(&self) -> Self;
    fn size(&self) -> u8;
}

/// The hidden type is `Send` too.
pub fn send_twin(it: &(dyn Twin + Drop + Send)) -> u8 {
    sent(it.twin()).size()
}
