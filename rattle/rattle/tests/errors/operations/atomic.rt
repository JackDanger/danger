// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::operations;

fn main() -> u8 {
    let pair = (1, 2);
    unsafe { operations::atomic_load::<(u8, u8)>(&pair) }.0
}
