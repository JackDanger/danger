// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// `Self::Item` would be a different type at each lifetime, though only a bound gives it.

trait Lends<'a> {
    type Item;
}

trait AlwaysLends: for<'a> Lends<'a, Item = &'a u8> {}

trait Extends: AlwaysLends {
    fn extend(short: &u8) -> &'static u8;
}

impl<T: AlwaysLends> Extends for T {
    fn extend(short: &u8) -> Self::Item {
        short
    }
}
