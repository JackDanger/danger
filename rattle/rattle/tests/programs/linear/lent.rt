// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

/// It is `Copy` at `'static`, and linear at any other lifetime.
struct Lent<'a>(&'a u8);

impl Clone for Lent<'static> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Lent<'static> {}

fn lent_a_local() {
    let local = 1;
    let _lent = Lent(&local);
}

fn main() {}
