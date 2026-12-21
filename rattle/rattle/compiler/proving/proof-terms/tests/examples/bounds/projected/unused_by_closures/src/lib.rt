// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure never uses an associated type, whose lifetime still narrows what its caller picks.

use core::marker::Unconditional;

pub trait Peek {
    fn peek(&self) -> &u8;
}

pub trait Source {
    type Memory: Peek;
}

pub struct Chunk<S: Source>(S::Memory);

fn test<T, F: FnOnce(&T) -> bool + Unconditional>(it: &T, f: F) -> bool {
    f(it)
}

pub fn always<S: Source>(chunk: &Chunk<S>) -> bool {
    test(chunk, |_| true)
}
