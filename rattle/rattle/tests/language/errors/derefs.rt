// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What a type dereferences to has to be known.

use core::ops::{Deref, DerefStr};

#[derive(Clone, Copy)]
struct Holder<T>(Option<T>);

impl Deref for Holder<u8> {
    type Target = Option<u8>;

    fn deref(&self) -> &Option<u8> {
        &self.0
    }
}

impl DerefStr for Holder<bool> {
    fn deref(&self) -> &str {
        "text"
    }
}

fn open() {
    let holder = Holder(None);
    let lent: &str = &holder;
    let known: Holder<bool> = holder;
}

fn known(number: Holder<u8>, text: Holder<bool>) -> bool {
    number.is_some() && text.is_empty()
}
