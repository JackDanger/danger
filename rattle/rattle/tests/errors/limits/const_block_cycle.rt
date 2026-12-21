// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function's constant can't call the function, even where the call would end.
const fn count(left: u8) -> u8 {
    if left == 0 { 1 } else { const { count(0) } }
}
