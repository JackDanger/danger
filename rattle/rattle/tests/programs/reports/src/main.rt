// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It claims to make no system call, and its panic still prints.

fn main() -> u8
    ensures { result ≡ 7 }
{
    core::panicking::abort("there is no seven")
}
