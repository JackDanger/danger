// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls that only meet bounds. `vector[index]` goes through the slice.

use super::Vec;
use core::ops::{Index, IndexMut};
use core::option::ToTarget;
use core::slice;

impl<T> Index<usize> for Vec<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T
        panics_only_if { length self.now ≤ index }
    {
        slice::checked_index(self, index)
    }
}

impl<T> IndexMut<usize> for Vec<T> {
    fn index_mut(&mut self, index: usize) -> &mut T
        panics_only_if { length self.old ≤ index }
    {
        slice::checked_index_mut(self, index)
    }
}

impl<'a, T> ToTarget for &'a Vec<T> {
    type Target = &'a [T];

    ghost to_target_gives = { λ it target. target.now ≡ it.now };

    fn to_target(it: &'a Vec<T>) -> &'a [T] {
        it
    }
}

impl<'a, T> ToTarget for &'a mut Vec<T> {
    type Target = &'a mut [T];

    ghost to_target_gives = { λ it target. (target.old ≡ it.old) × (it.new ≡ target.new) };

    fn to_target(it: &'a mut Vec<T>) -> &'a mut [T] {
        it
    }
}
