// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these is refused.

use alloc::Owns;

/// `DifferentParameters`
pub struct Swapped<A, B>(A, B);

unsafe impl<A, B> Owns for Swapped<B, A> {
    ghost Value = { A };
}

/// `OtherInvariant`
pub struct Checked { value: u8, ghost is_small: { value < 10 } }

unsafe impl Owns for Checked {
    ghost Value = { ℕ };
}
