// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn rest(bytes: &[u8], start: usize) -> &[u8] {
    &bytes[start..]
}

fn main() -> u8 {
    rest(&[1, 2], 3).len() as u8
}
