// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub fn percent(x: f64) -> u32
    ensures { result < 100 }
{
    if x < 100.0 { x as u32 } else { 99 }
}
