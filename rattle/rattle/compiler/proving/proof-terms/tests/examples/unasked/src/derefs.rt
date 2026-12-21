// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Several clauses, and a supertrait's member, that all say nothing by default.

use core::ops::{Deref, DerefMut, DerefSlice, DerefSliceMut};

struct Wrapper<T>(T);

impl<T> Deref for Wrapper<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for Wrapper<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

struct Bytes([u8; 2]);

impl DerefSlice for Bytes {
    type Elem = u8;

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl DerefSliceMut for Bytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}
