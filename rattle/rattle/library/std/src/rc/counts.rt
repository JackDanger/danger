// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unsafe steps that `Weak` is made of.

use core::marker::{Owns, PhantomData};
use core::ptr::NonNull;
use crate::alloc::deallocate_one;
use crate::intrinsics;
use crate::sync::ArcInner;
use super::Rc;

/// It keeps an `Rc`'s block, but not its value.
pub(super) struct Observer<T>(pub(super) NonNull<ArcInner<T>>);

unsafe impl<T> Owns for Observer<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.rc.observer_definition Self-mir T-name };
}

impl<#[may_dangle] T> Observer<T> {
    pub(super) fn release(self) {
        let inner = self.0;
        intrinsics::forget(self);
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };

        let observers = unsafe { (*place).observers };
        if observers > 1 {
            unsafe { (*place).observers = observers - 1 };
            return;
        }
        unsafe { deallocate_one(inner) };
    }
}

unsafe impl<#[may_dangle] T> Drop for Observer<T> {
    fn drop(&mut self) {
        Observer(self.0).release();
    }
}

/// The right to take one step on a block's counts, which an owner or an observer lends.
pub(super) struct Counts<'a, T>(pub(super) NonNull<ArcInner<T>>, pub(super) PhantomData<&'a ()>);

unsafe impl<'a, T> Owns for Counts<'a, T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.rc.counts_definition Self-mir T-name lifetime-a };
}

impl<'a, T> Counts<'a, T> {
    pub(super) fn of_owner(owner: &'a Rc<T>) -> Counts<'a, T> {
        Counts(owner.0, PhantomData)
    }

    pub(super) fn as_ptr(self) -> *const T {
        let Counts(inner, _) = self;
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };
        unsafe { &raw const (*place).value }
    }

    pub(super) fn owners(self) -> usize {
        let Counts(inner, _) = self;
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };
        unsafe { (*place).owners }
    }

    pub(super) fn observers(self) -> usize {
        let Counts(inner, _) = self;
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };
        unsafe { (*place).observers }
    }

    /// It fails if the count is 0 or full.
    pub(super) fn try_own(self) -> Option<Rc<T>> {
        let Counts(inner, _) = self;
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };

        let owners = unsafe { (*place).owners };
        if (owners == 0) | (owners == !0) {
            return None;
        }
        unsafe { (*place).owners = owners + 1 };
        Some(Rc(inner))
    }

    /// It fails if the count is full.
    pub(super) fn try_observe(self) -> Option<Observer<T>> {
        let Counts(inner, _) = self;
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };

        let observers = unsafe { (*place).observers };
        if observers == !0 {
            return None;
        }
        unsafe { (*place).observers = observers + 1 };
        Some(Observer(inner))
    }
}
