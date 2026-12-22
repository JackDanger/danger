// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program with a claim about IO may ask how many processors it has.

fn main() -> u8
    always io { ⊤ }
{
    if std::thread::available_parallelism().is_ok() { 0 } else { 1 }
}
