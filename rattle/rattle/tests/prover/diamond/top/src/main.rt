// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It calls `bottom`, whose contracts reach it only through the crates between them.

#[total]
fn main() -> u8
    ensures { result ≡ 3 }
{
    both::Marked::mark(&both::wrap(3));
    whole::same(both::unwrap(both::wrap(3)))
}
