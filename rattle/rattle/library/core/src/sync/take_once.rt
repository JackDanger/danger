// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::cell::UnsafeCell;
use crate::intrinsics;
use crate::marker::Owns;

const THERE: u32 = 0;
const TAKEN: u32 = 1;

/// A value that the first of many threads takes. It never waits.
pub struct TakeOnce<T> {
    state: UnsafeCell<u32>,
    slot: UnsafeCell<Option<T>>,
}

unsafe impl<T> Owns for TakeOnce<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.taking.definition Self-mir T-name };
}

unsafe impl<T: Send> Send for TakeOnce<T> {}

unsafe impl<T: Send> Sync for TakeOnce<T> {}

impl<T> TakeOnce<T> {
    pub const fn new(value: T) -> TakeOnce<T> {
        TakeOnce { state: UnsafeCell(THERE), slot: UnsafeCell(Some(value)) }
    }

    pub fn take(&self) -> Option<T> {
        let state = &raw const self.state as *mut u32;
        let slot = &raw const self.slot as *mut Option<T>;
        unsafe {
            if intrinsics::compare_exchange(state, THERE, TAKEN) != THERE {
                return None;
            }
            let value = intrinsics::load(slot);
            intrinsics::store(slot, None);
            value
        }
    }
}

unsafe impl<#[may_dangle] T: Drop> Drop for TakeOnce<T> {
    fn drop(&mut self);
}
