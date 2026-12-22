// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a field has an attribute

struct S {
    #[cfg(test)]
    x: u8,
}

fn main() -> u8 { core::mem::size_of::<S>() as u8 }
