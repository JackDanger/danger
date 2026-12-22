// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Memory changes owners through an `AtomicPtr`, so the pointer that a swap finds can be followed.

use core::marker::Owns;
use core::sync::atomic::{AtomicPtr, Ordering};

/// It owns the byte that it points to, which is 42.
pub struct Slot(AtomicPtr<u8>);

unsafe impl Owns for Slot {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.definition Self-mir };
}

unsafe impl Sync for Slot {}

#[total]
pub unsafe fn trade(slot: &Slot, given: *mut u8) -> u8
    requires* { specs.letter given }
    ensures { result ≡ 42 }
{
    let taken = slot.0.swap(given, Ordering::AcqRel);
    unsafe { *taken }
}
