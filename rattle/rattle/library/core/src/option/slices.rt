// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Option` as a slice of at most one element.

use crate::slice;

impl<T> Option<T> {
    pub fn as_slice(&self) -> &[T]
        ensures { elim self.now [ Some it ↦ result.now ≡ [ it ] | None ↦ result.now ≡ [] ] }
    {
        match self {
            Some(it) => slice::from_ref(it),
            None => slice::empty(),
        }
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            Some(it) => slice::from_mut(it),
            None => slice::empty_mut(),
        }
    }
}
