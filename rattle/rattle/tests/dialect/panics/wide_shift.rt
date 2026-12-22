// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn shift(a: u8, b: u128) -> u8 {
    a << b
}

/// The amount's low half is in range.
fn main() -> u8 {
    shift(1, 1 << 64)
}
