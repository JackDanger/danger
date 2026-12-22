// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 9

#![dialect(Rust)]

struct Counter(u8);

impl Counter {
    fn bumped(mut self: Box<Self>) -> Box<Self> { self.0 += 1; self }
    fn into_count(self: Box<Self>) -> u8 { self.0 }
}

fn main() -> u8 { Box::new(Counter(8)).bumped().into_count() }
