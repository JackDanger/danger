// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that owns a value of one word, with no heap.

use crate::intrinsics::{self, MaybeUninit};
use crate::marker::Owns;
use crate::object::{DynDrop, FromSized, MutDyn, RefDyn, Table};
use crate::ptr::NonNull;

type Word<D> = MaybeUninit<NonNull<D>>;

/// It is as a `Box<D>`, but its value lies where the pointer would.
pub(super) struct Handle<D> {
    word: Word<D>,
    table: NonNull<()>,
}

unsafe impl<D> Owns for Handle<D> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.handle.definition Self-mir D-name };
}

unsafe impl<D: Send + Sync> Send for Handle<D> {}
unsafe impl<D: Send + Sync> Sync for Handle<D> {}

/// It coerces to a `Handle`, which panics unless `T` has a pointer's size and alignment.
#[dyn_form(Handle)]
pub(super) struct OneWord<T>(pub(super) T);

impl<T, D> FromSized<OneWord<T>> for Handle<D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { λ _ _ _. ⊤ };

    #[partial]
    #[inline]
    fn from_sized(source: OneWord<T>, table: Table<T, D>) -> Handle<D> {
        let OneWord(value) = source;
        hide(value, table)
    }
}

#[inline]
fn hide<T, D>(value: T, table: Table<T, D>) -> Handle<D>
    panics_only_if { ⊤ }
{
    if intrinsics::size_of::<T>() != intrinsics::size_of::<Word<D>>() {
        intrinsics::abort();
    }
    if intrinsics::align_of::<T>() != intrinsics::align_of::<Word<D>>() {
        intrinsics::abort();
    }

    let mut word: Word<D> = unsafe { intrinsics::uninit() };
    unsafe { intrinsics::store(&raw mut word as *mut T, value) };
    Handle { word, table: unsafe { intrinsics::retype(table) } }
}

impl<D> Handle<D> {
    #[inline]
    pub(super) fn as_ref(&self) -> RefDyn<'_, D> {
        let table = self.table;
        unsafe { RefDyn::from_parts(intrinsics::retype(&self.word), table) }
    }

    #[inline]
    pub(super) fn as_mut(&mut self) -> MutDyn<'_, D> {
        let table = self.table;
        unsafe { MutDyn::from_parts(intrinsics::retype(&mut self.word), table) }
    }
}

impl<D: DynDrop> Drop for Handle<D> {
    #[inline]
    fn drop(&mut self)
        total_if { (D-is_total ≡ true) × ((value : _) → D-Drop.drop-total_if this-call value) }
        panics_only_if { (value : _) × D-Drop.drop-allows this-call value panic }
    {
        let table = self.table;
        let value = unsafe { intrinsics::retype(&mut self.word) };
        unsafe { intrinsics::drop_from(table, value) };
    }
}
