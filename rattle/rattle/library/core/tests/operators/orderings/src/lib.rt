// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tests of an `Ordering` that allow a tie.

use core::cmp::Ordering;

pub fn each_case() -> bool
    ensures { result ≡ true }
{
    Ordering::Less.is_le()
        && Ordering::Equal.is_le()
        && !Ordering::Greater.is_le()
        && !Ordering::Less.is_ge()
        && Ordering::Equal.is_ge()
        && Ordering::Greater.is_ge()
}

pub fn is_at_most(a: u32, b: u32) -> bool
    ensures { (result ≡ true) ↔ (a ≤ b) }
{
    a.cmp(&b).is_le()
}

pub fn is_at_least(a: u32, b: u32) -> bool
    ensures { (result ≡ true) ↔ (b ≤ a) }
{
    a.cmp(&b).is_ge()
}
