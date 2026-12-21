// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Entries, calls and returns. It doesn't use `core`.

#![total]

pub fn nothing() {}

pub fn latter(first: bool, second: bool) -> bool
    requires { first ≡ true }
    ensures { result ≡ second }
{
    second
}

pub fn forward(flag: bool) -> bool
    ensures { result ≡ flag }
{
    latter(true, flag)
}

#[partial]
pub fn confined() {}

#[partial]
#[unconfined]
pub fn roaming() {
    confined()
}

#[partial]
#[unconfined]
pub fn roaming_too() {
    roaming()
}
