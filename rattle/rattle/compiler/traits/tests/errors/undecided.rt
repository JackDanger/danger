// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// No body may be lowered against these impls, though it names neither.

use core::ops::Deref;

struct Owner(u8);

impl<T> Drop for Owner {
    fn drop(&mut self) {
        let Owner(_) = *self;
    }
}

impl<T> Deref for Owner {
    type Target = u8;

    fn deref(&self) -> &u8 {
        &self.0
    }
}

fn drops(owner: Owner) {}

fn derefs(owner: &Owner) -> u8 {
    **owner
}
