// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Only the backend refuses a type of this size.

fn unused(index: usize) -> u8 {
    let all = [[1u8; 1 << 40]; 1 << 30];
    all[index][index]
}

fn main() -> u8 {
    1
}
