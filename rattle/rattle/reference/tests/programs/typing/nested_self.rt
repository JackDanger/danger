// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 3

//! A method is one candidate, though the receiver's type has its impl's head twice.

struct Wrap<T>(T);

impl<T> Wrap<T> {
    fn inner(self) -> T {
        let Wrap(value) = self;
        value
    }
}

fn main() -> u8 {
    Wrap(Wrap(3u8)).inner().inner()
}
