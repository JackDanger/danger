// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// `Self::Item` would be a different type at each lifetime.

trait Lends<'a> {
    type Item;
}

struct Same;

impl<'a> Lends<'a> for Same {
    type Item = &'a u8;
}

trait Lengthens: for<'a> Lends<'a, Item = &'a u8> {
    fn lengthen(short: &u8) -> &'static u8;
}

impl Lengthens for Same {
    fn lengthen(short: &u8) -> Self::Item {
        short
    }
}
