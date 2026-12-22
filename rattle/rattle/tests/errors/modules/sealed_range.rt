// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A wrong `cut` would split a slice past its end, so only core implements the trait.

use core::slice::OneSidedRange;

struct Far;

impl OneSidedRange<usize> for Far {
    fn cut(self, len: usize) -> Option<(bool, usize)> {
        let Far = self;
        Some((true, len + 1))
    }
}
