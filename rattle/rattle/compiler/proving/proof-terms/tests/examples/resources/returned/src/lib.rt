// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Returned types that can go to another thread, and some that can't.

use core::cell::Cell;

pub fn send<T: Send>(value: T) -> T {
    value
}

pub trait Job: Send {
    fn run(self) -> u8;
}

impl Job for u8 {
    fn run(self) -> u8 {
        self
    }
}

/// It is `Send` by a supertrait.
pub fn job(n: u8) -> impl Job {
    n
}

pub fn constant(n: u8) -> impl Fn() -> u8 + Send + Sync + Drop {
    move || n
}

pub fn keep<T: Send + Drop>(value: T) -> impl FnOnce() -> T + Send + Drop {
    move || value
}

pub fn read<'a, T: Sync + Copy>(value: &'a T) -> impl FnMut() -> T + Send + Drop + 'a {
    move || *value
}

pub fn wrapped(n: u8) -> impl FnOnce() -> u8 + Send {
    let inner = job(n);
    move || inner.run()
}

pub fn owning(n: u8) -> impl Fn() -> u8 + Send + Drop {
    let cell = Cell::new(n);
    move || cell.replace(0)
}

/// This one stays on its thread.
pub fn borrowing<'a>(cell: &'a Cell<u8>) -> impl Fn() -> u8 + Drop + 'a {
    move || cell.replace(0)
}

pub fn sent(n: u8) -> u8 {
    send(constant(n));
    send(keep(owning(n)));
    send(read(&n));
    send(job(n)).run()
}

pub async fn ready(n: u8) -> u8 {
    n
}

pub async fn across(n: u8) -> u8 {
    let cell = Cell::new(n);
    let shared = &cell;
    ready(n).await;
    shared.replace(0)
}

fn share<T: Sync>(_: &T) {}

pub fn share_constant() {
    share(&constant(1));
}

pub trait Reading {
    fn value(&self) -> u8;
}

/// The bound has to last for `'b`, though `'a` is written first.
pub fn outlast<'a, 'b, T: Reading + 'a + 'b>(_: &'a T, kept: &'b T) -> &'b (dyn Reading + 'b) {
    kept
}
