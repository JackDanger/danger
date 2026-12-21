// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function needs a law of multiplication.

#![total]
#![never_panics]

pub fn volume(a: i64, b: i64, c: i64) -> Option<i64>
    ensures { (it : _) → result ≡ Some it → it ≡ a *ℤ (b *ℤ c) }
{
    a.checked_mul(b)?.checked_mul(c)
}

pub fn shared_factor(a: i64, b: i64, c: i64) -> Option<i64>
    ensures { (it : _) → result ≡ Some it → it ≡ a *ℤ b +ℤ a *ℤ c }
{
    a.checked_mul(b.checked_add(c)?)
}
