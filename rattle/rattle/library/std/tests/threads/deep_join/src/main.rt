// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Work that needs more than the default stack keeps its postcondition.

use std::thread;

/// Returns `value`, from this many calls deep.
#[partial]
fn descend(depth: u32, value: u8) -> u8
    ensures { result ≡ value }
{
    if depth == 0 {
        value
    } else {
        descend(depth - 1, value).min(value)
    }
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    let (deep, ()) = thread::join_with_stack(
        128 << 20,
        || -> u8
            ensures { result ≡ 7 }
        { descend(600_000, 7) },
        || {},
    );
    deep
}
