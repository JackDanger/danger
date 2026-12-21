// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The program's claim is about every predicate, so it is in `Type 1`.

#[total]
fn main<level l>() -> u8
where
    l >= 1,
    logic l
    ensures { (P : ℕ → Type 0) → P 7 → P result }
{
    7
}
