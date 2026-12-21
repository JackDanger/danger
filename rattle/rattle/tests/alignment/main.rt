// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes the largest alignment as its argument.

mod checks;

fn main() -> u8 {
    match std::env::args().nth(1).map(|it| it.parse::<usize>()) {
        Some(Ok(widest)) => checks::run(widest),
        _ => 1,
    }
}
