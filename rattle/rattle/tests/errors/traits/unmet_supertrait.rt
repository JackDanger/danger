// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// No body may be compiled against an impl that lacks a supertrait's witness.

use core::ops::{Deref, DerefMut};

#[derive(Clone, Copy)]
struct Tagged<T>(u8, T);

impl Deref for Tagged<u8> {
    type Target = u8;

    fn deref(&self) -> &u8 {
        &self.0
    }
}

impl<T> DerefMut for Tagged<T> {
    fn deref_mut(&mut self) -> &mut u8 {
        &mut self.0
    }
}

fn write(mut tagged: Tagged<u8>) {
    *tagged = 5;
}
