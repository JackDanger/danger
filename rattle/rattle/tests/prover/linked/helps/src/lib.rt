// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The build lists it after `calls`, and the verdict has to link it before.

pub fn at_most(value: u8, limit: u8) -> u8
    ensures { result ≤ limit }
{
    if value < limit { value } else { limit }
}
