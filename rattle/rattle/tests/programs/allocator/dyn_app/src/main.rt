// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use allocator::fits_in_heap;

fn main() -> u8
    ensures { result ≤ 1 }
{
    if fits_in_heap(64) {
        return 1;
    }
    0
}
