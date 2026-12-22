// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It has all of `bottom`'s contracts, and is also passed a part.

#[total]
pub fn same(value: u8) -> u8
    ensures { result ≡ value }
{
    bottom::same(left::wrap(value).inner.value)
}
