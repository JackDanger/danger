// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that is built at O3 with no verdict can read its arguments.

fn main() -> u8 {
    match std::env::args().next() {
        Some(path) if path.contains("arguments") => 0,
        _ => 1,
    }
}
