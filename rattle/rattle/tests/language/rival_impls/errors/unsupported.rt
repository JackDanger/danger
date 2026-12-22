// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Only an associated type keeps these apart.

#![dialect(Rust)]

struct Wide;
struct Holder<T>(T);

impl Iterator for Wide {
    type Item = u16;

    fn next(&mut self) -> Option<u16> {
        None
    }
}

trait Gives {
    type Out;
}

impl<T: Iterator<Item = u8>> Gives for Holder<T> {
    type Out = u8;
}

impl Gives for Holder<Wide> {
    type Out = String;
}

fn main() {}
