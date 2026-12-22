// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Endless recursion through C overflows its stack, and doesn't go on in a new one.

unsafe extern "C" {
    safe fn descend_in_c() -> i32;
}

#[unsafe(no_mangle)]
pub extern "C" fn descend() -> i32 {
    descend_in_c()
}

fn main() -> u8 {
    descend();
    0
}
