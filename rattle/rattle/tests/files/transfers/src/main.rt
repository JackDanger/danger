// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a line break. If it returns, nothing else has reached its output, by any call.

use std::io;

#[never_panics]
fn main() -> u8
    always io { specs.Own (λ _. ⊤) io.log }
    ensures io { specs.Breaks (specs.all_calls io.log) }
{
    let line_break = [10];
    let _ = io::write(1, &line_break);
    0
}
