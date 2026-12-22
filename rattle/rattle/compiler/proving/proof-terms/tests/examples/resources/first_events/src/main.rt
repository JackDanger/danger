// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `main`'s `io.old` is empty.

fn quiet() -> bool
    requires io { length io.old ≡ 0 }
    always io { length io.old ≡ 0 }
    ensures io { io.new ≡ io.old }
{
    true
}

/// A branch or a loop that does no IO leaves the events as they were.
fn counts(mut number: u8) -> bool
    requires io { length io.old ≡ 0 }
    always io { length io.old ≡ 0 }
    ensures io { io.new ≡ io.old }
{
    'early: {
        if quiet() {
            break 'early;
        }
        number = 1;
    }
    for _ in 0..number {}
    quiet()
}

fn main() -> u8
    always io { length io.old ≡ 0 }
{
    if quiet() {
        quiet();
    }
    0
}
