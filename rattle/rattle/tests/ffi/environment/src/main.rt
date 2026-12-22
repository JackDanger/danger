// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The environment is the one that C's constructors leave.

use std::env;

unsafe extern "C" {
    safe fn adds() -> bool;
}

fn main() -> u8 {
    if env::var_bytes(b"REMOVED").is_some() {
        return 1;
    }
    if matches!(env::var("ADDED"), Ok(value) if value == "2") != adds() {
        return 2;
    }
    if env::args().count() == 2 { 0 } else { 3 }
}
