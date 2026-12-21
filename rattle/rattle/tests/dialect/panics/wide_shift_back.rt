// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn shift(a: u8, b: i128) -> u8 {
    a >> b
}

/// The amount's low half is in range.
fn main() -> u8 {
    shift(1, i128::MIN + 1)
}
