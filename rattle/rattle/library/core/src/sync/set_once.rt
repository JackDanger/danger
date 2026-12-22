// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::cell::UnsafeCell;
use crate::intrinsics;
use crate::marker::Owns;

pub(super) const EMPTY: u32 = 0;
pub(super) const FILLING: u32 = 1;
pub(super) const FULL: u32 = 2;

/// A `OnceCell` that threads may share. It never waits, and `std`'s `OnceLock` adds that.
pub struct SetOnce<T> {
    state: UnsafeCell<u32>,
    slot: UnsafeCell<Option<T>>,
}

unsafe impl<T> Owns for SetOnce<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost agrees = { true };
    ghost definition = { specs.once_cell.set_once_definition Self-mir T-name };
}

unsafe impl<T: Send> Send for SetOnce<T> {}

unsafe impl<T: Send + Sync> Sync for SetOnce<T> {}

impl<T> SetOnce<T> {
    pub const fn new() -> SetOnce<T> {
        SetOnce { state: UnsafeCell(EMPTY), slot: UnsafeCell(None) }
    }

    #[inline]
    pub fn get(&self) -> Option<&T> {
        match self.filled() {
            Some(Some(value)) => Some(value),
            _ => None,
        }
    }

    pub fn get_mut(&mut self) -> Option<&mut T> {
        self.slot_mut().as_mut()
    }

    /// The value comes back if an earlier call has set it, or has begun to.
    pub fn set(&self, value: T) -> Result<(), T>
        ensures { (it : T) → result ≡ Err it → it ≡ value }
    {
        match self.fill(move || ensures { result ≡ value } { value }) {
            None => Ok(()),
            Some(give) => Err(give()),
        }
    }

    /// Like `set`, but only the first call makes its value. Any other gets its closure back.
    pub fn set_with<F: FnOnce() -> T>(&self, make: F) -> Result<(), F>
        requires { F-FnOnce.pre make tt }
        ensures { (it : F) → result ≡ Err it → it ≡ make }
        total_if { F-FnOnce.call_once-total_if this-call make tt }
        panics_only_if { F-FnOnce.call_once-allows this-call make tt panic }
    {
        match self.fill(make) {
            None => Ok(()),
            Some(unused) => Err(unused),
        }
    }

    pub fn into_inner(self) -> Option<T> {
        let SetOnce { state, slot } = self;
        intrinsics::forget(state);
        let UnsafeCell(value) = slot;
        value
    }

    fn slot_mut(&mut self) -> &mut Option<T> {
        unsafe { &mut *(&raw mut self.slot as *mut Option<T>) }
    }

    #[inline]
    fn filled(&self) -> Option<&Option<T>> {
        if unsafe { intrinsics::atomic_load(&raw const self.state as *const u32) } == FULL {
            Some(unsafe { &*(&raw const self.slot as *const Option<T>) })
        } else {
            None
        }
    }

    fn fill<F: FnOnce() -> T>(&self, make: F) -> Option<F>
        requires { F-FnOnce.pre make tt }
        ensures { (it : F) → result ≡ Some it → it ≡ make }
        total_if { F-FnOnce.call_once-total_if this-call make tt }
        panics_only_if { F-FnOnce.call_once-allows this-call make tt panic }
    {
        let state = &raw const self.state as *mut u32;
        let slot = &raw const self.slot as *mut Option<T>;
        unsafe {
            if intrinsics::compare_exchange(state, EMPTY, FILLING) != EMPTY {
                return Some(make);
            }
            intrinsics::store(slot, Some(make()));
            intrinsics::atomic_store(state, FULL);
        }
        None
    }
}

unsafe impl<#[may_dangle] T: Drop> Drop for SetOnce<T> {
    fn drop(&mut self);

    #[inline]
    const fn drops_nothing() -> bool {
        T::drops_nothing()
    }
}
