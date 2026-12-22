// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Nor can another crate give one of core's ranges a second impl.

use core::ops::RangeTo;
use core::slice::OneSidedRange;

impl OneSidedRange<usize> for RangeTo<usize> as Past {
    fn cut(self, len: usize) -> Option<(bool, usize)> {
        Some((true, len + 1))
    }
}
