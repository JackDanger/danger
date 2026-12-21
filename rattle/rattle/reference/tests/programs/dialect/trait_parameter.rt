// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 1

#![dialect(Rust)]

struct Sets<'a>(&'a mut u8);

impl Drop for Sets<'_> { fn drop(&mut self) { *self.0 = 1; } }

trait Sink<T> { fn eat(&self, _it: T) {} }

struct Bin;

impl<'a> Sink<Sets<'a>> for Bin {}

fn main() -> u8 {
    let mut n = 0;
    Bin.eat(Sets(&mut n));
    n
}
