// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An invariant on an atomic names a type parameter that only a `PhantomData` mentions.

use core::marker::{Owns, PhantomData};
use core::operations::load;
use core::sync::atomic::{AtomicPtr, Ordering};

/// It owns the `T` that it points to.
pub struct Slot<T>(AtomicPtr<u8>, PhantomData<*mut T>);

unsafe impl<T> Owns for Slot<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.definition Self-mir T-name };
}

#[total]
pub unsafe fn trade<T>(slot: &Slot<T>, given: *mut u8) -> T
    requires* { specs.letter T-name given }
{
    let taken = slot.0.swap(given, Ordering::AcqRel);
    unsafe { load(taken as *const T) }
}
