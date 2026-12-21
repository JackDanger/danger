// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that has a result stays confined beside an unconfined `main`.

#[unconfined]
fn main() {}

#[test]
fn gives_a_status() -> u8
    ensures { result ≡ 0 }
{
    0
}
