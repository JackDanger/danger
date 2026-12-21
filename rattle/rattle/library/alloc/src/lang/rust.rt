// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector's methods that compare, for types with no laws.

mod equality;

use crate::alloc::Allocator;
use crate::vec::Vec;
use core::lang::rust::LoosePartialEq;
use core::marker::Unconditional;

impl<T: Drop, A: Allocator> Vec<T, A> {
    #[partial]
    #[never_panics]
    pub fn dedup(&mut self)
    where
        T: LoosePartialEq,
    {
        self.dedup_by(|later, earlier| T::eq(later, earlier));
    }

    #[partial]
    #[never_panics]
    pub fn dedup_by_key<K, F>(&mut self, mut key_of: F)
    where
        K: LoosePartialEq + Drop,
        F: FnMut(&mut T) -> K + Unconditional + Drop,
    {
        self.dedup_by(|later, earlier| K::eq(&key_of(later), &key_of(earlier)));
    }
}
