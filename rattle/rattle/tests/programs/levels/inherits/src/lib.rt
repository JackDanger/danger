// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses and a ghost parameter in `Type 1`.

/// Whatever holds of `x` holds of the result.
#[total]
pub fn same<level l>(x: u8) -> u8
where
    l >= 1,
    logic l
    ensures { specs.Inherits x result }
{
    x
}

/// It has no bound, though its neighbors do.
#[total]
pub fn seven() -> u8
    ensures { result ≡ 7 }
{
    7
}

/// The caller picks a property.
#[total]
pub fn keep<level l>(x: u8) -> u8
where
    l >= 1,
    logic l
    ghost holds: { ℕ → Type 0 }
    requires { holds x }
    ensures { holds result }
{
    same(x)
}
