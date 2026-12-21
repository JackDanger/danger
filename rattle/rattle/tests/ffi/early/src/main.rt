// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program starts with its `main`, so a call from one of C's constructors panics.

#[unsafe(no_mangle)]
pub extern "C" fn too_soon() {}

fn main() -> u8 {
    0
}
