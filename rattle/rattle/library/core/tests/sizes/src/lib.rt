// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total callers of `size_of` and `align_of`.

#![total]

use core::mem::{align_of, align_of_val, size_of, size_of_val};

pub fn of_both<A, B>() -> usize {
    size_of::<A>() + size_of::<B>()
}

pub fn with_slack<T>(value: &T) -> usize {
    size_of_val(value) + (align_of_val(value) - 1)
}

pub fn misalignment<T>(address: usize) -> usize {
    address % align_of::<T>()
}

const WORD: usize = size_of::<u32>();

pub fn words_in(bytes: &[u8]) -> usize
    ensures { result ≡ length bytes.now / 4 }
{
    bytes.len() / WORD
}

pub fn halves_in(bytes: &[u8]) -> usize
    ensures { result ≡ length bytes.now / 2 }
{
    bytes.len() / const { size_of::<u16>() }
}
