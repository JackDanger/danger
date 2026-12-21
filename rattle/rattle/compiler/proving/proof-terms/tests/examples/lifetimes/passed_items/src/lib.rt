// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passing on a bound that fixes an associated type, to a callee that gives its subject a lifetime.

#![dialect(Rust)]

use std::future::Future;

fn lend<I: Iterator>(it: &mut I) -> &mut I {
    it
}

pub fn for_ever<T, I: Iterator<Item = T> + 'static>(mut it: I) -> Option<T> {
    lend(&mut it).next()
}

pub fn at_a_borrow<'a, I: Iterator<Item = &'a u8>>(mut it: I) -> Option<&'a u8> {
    lend(&mut it).next()
}

pub fn returned<'r, T: 'r, I: Iterator<Item = T>>(it: &'r mut I) -> &'r mut I {
    lend(it)
}

async fn output<F: Future>(future: F) -> F::Output {
    future.await
}

pub async fn awaited<T, F: Future<Output = T>>(future: F) -> T {
    output(future).await
}
