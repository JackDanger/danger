// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 11

const WIDE: u32 = 1 << 2;

#[derive(Clone, Copy)]
struct Row([u8; Self::COUNT]);

impl Row {
    const COUNT: usize = WIDE as usize * 2 - 1;
}

fn main() -> u8 {
    let row = Row([0; Row::COUNT]);
    (row.0.len() + [0u8; WIDE as usize].len()) as u8
}
