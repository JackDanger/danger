// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A marker is asked of a type that only a callee's bound has.

fn shares<T>()
where
    (T, u8): Sync,
{
}

pub fn by_function() {
    shares::<u8>()
}

pub trait Run {
    fn run();
}

pub struct Wrapper<T>(T);

impl<T> Run for Wrapper<T>
where
    (T, u16, u16): Send,
{
    fn run() {}
}

fn runs<R: Run>() {
    R::run()
}

pub fn by_impl() {
    runs::<Wrapper<u8>>()
}

fn sends<T>()
where
    core::cell::Cell<T>: Send,
{
}

/// The witness is a written impl, whose only argument is `u8`.
pub fn by_written_impl() {
    sends::<u8>()
}
