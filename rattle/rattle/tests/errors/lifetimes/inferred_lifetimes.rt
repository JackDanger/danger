// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Inference ignores lifetimes, but it mustn't lose these.

trait Lend<'a> {
    type Item;
}

impl<'a> Lend<'a> for u8 {
    type Item = &'a u8;
}

fn lengthen<'a>(short: <u8 as Lend<'a>>::Item) -> &'static u8 {
    short
}

fn ignore<T: Drop>(value: T) {}

// One `T` can't be `&'a u8` for every `'a`.
fn for_every_lifetime() -> fn(&u8) {
    ignore
}
