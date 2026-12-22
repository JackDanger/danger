// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a slice through a raw pointer.

ghost { from native.List use get_elem? };

/// The byte at `index`, with no check.
#[total]
pub unsafe fn byte_at(bytes: &[u8], index: usize) -> u8
    requires { index < length bytes.now }
    ensures { get_elem? bytes.now index ≡ Some result }
{
    unsafe { *bytes.as_ptr().add(index) }
}
