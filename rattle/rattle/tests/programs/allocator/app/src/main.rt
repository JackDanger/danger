// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use allocator::{Global, has_room};

#[total]
fn main() -> u8
    ensures { result ≤ 1 }
{
    let heap = Global;
    if has_room(&&heap, 64) {
        return 1;
    }
    0
}
