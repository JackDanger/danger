// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

/// Returns 0, from this many calls deep.
pub fn descend(depth: u32) -> u8 {
    if depth == 0 { 0 } else { descend(depth - 1) / 2 }
}
