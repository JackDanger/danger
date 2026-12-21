// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::intrinsics;

/// For an `allocate_zeroed` that can't tell what its block holds.
#[inline]
pub unsafe fn write_zeros(p: *mut u8, size: usize)
    requires* { specs.bytes_at p size }
    ensures* { specs.zeros_at p size }
    spec { λ run. limited_to (λ _ _ _. no_effects) this-clauses run }
{
    unsafe { intrinsics::fill_bytes(p, 0, size) }
}
