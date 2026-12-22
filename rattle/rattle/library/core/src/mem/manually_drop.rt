// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::lang::rust;
use crate::ops::{Deref, DerefMut};

/// A value that is leaked, unless it is taken out again.
#[lang = "manually_drop"]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(rust::LoosePartialEq, rust::LooseEq, rust::LoosePartialOrd, rust::LooseOrd, rust::LooseHash)]
pub struct ManuallyDrop<T> {
    value: T,
}

impl<T> ManuallyDrop<T> {
    pub const fn new(value: T) -> ManuallyDrop<T>
        ensures { result.value ≡ value }
    {
        ManuallyDrop { value }
    }

    pub const fn into_inner(slot: ManuallyDrop<T>) -> T
        ensures { result ≡ slot.value }
    {
        let ManuallyDrop { value } = slot;
        value
    }
}

impl<T: Default> Default for ManuallyDrop<T> {
    ghost is_default = { λ it. T-Default.is_default it.value };

    fn default() -> Self {
        ManuallyDrop { value: T::default() }
    }
}

/// The compiler doesn't drop its field. The bound is so that nobody loses a linear value by mistake.
unsafe impl<#[may_dangle] T: Drop> Drop for ManuallyDrop<T> {
    const fn drop(&mut self);

    #[inline]
    const fn drops_nothing() -> bool {
        true
    }
}

impl<T> Deref for ManuallyDrop<T> {
    type Target = T;

    ghost deref_gives = { λ it target. target ≡ it.value };

    fn deref(&self) -> &T {
        &self.value
    }
}

impl<T> DerefMut for ManuallyDrop<T> {
    ghost deref_mut_gives = { λ it target. target ≡ it.value };
    ghost writes_back = { λ _ value after. after ≡ record { value = value } };

    fn deref_mut(&mut self) -> &mut T {
        &mut self.value
    }
}
