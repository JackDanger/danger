// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum that fits ends and doesn't panic.

ghost { from std.List use foldl };

#[total]
#[never_panics]
pub fn added(numbers: &[u32]) -> u32
    requires { foldl (λ total x. total + x) 0 numbers.now < 2 ^ 32 }
{
    numbers.iter().sum()
}
