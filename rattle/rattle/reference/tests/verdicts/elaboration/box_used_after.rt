// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a use of a box after a move out of it

#![dialect(Rust)]

struct Owned(u8);

fn main() -> u8 {
    let pair = Box::new((7u8, Owned(1)));
    let _second = pair.1;
    pair.0
}
