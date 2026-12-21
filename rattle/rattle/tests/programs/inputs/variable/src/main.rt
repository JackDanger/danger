// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Exits with the first byte of the variable `MODE`, or with 0 if it has none.

#![never_panics]
#![total]

use std::env;

#[never_panics]
#[total]
fn main() -> u8
    ensures { result ≡ specs.first_byte (specs.mode this-call.inputs.environment) }
{
    let Some(value) = env::var_bytes("MODE".as_bytes()) else {
        return 0;
    };
    if value.len() == 0 {
        return 0;
    }
    value[0]
}
