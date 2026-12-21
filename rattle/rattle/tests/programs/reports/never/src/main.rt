// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It links the same code, and is proved not to reach it.

#[total]
fn main() -> u8
    ensures { result ≡ 7 }
{
    Some(7).unwrap()
}
