// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::mem::discriminant;

#[derive(Drop)]
struct Plain {
    byte: u8,
}

fn same<T>(a: &T, b: &T) -> bool {
    discriminant(a) == discriminant(b)
}

fn main() {
    discriminant(&1u8);
    discriminant(&Plain { byte: 0 });
}
