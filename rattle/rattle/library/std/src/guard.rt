// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A drop that consumes its value, for types that also have to give that value back.

use core::mem::ManuallyDrop;
use core::ops::{Deref, DerefMut};
use crate::intrinsics;

pub(crate) trait Finish<level l> logic l {
    ghost finish_gives: { Self → Type l } = { λ _. Unit {l} };

    fn finish(self)
        ensures { finish_gives self };
}

/// Dropping it calls `finish` on its value.
pub(crate) struct Guard<T>(ManuallyDrop<T>);

impl<T> Guard<T> {
    pub(crate) fn new(value: T) -> Guard<T>
        ensures { result.field-0.value ≡ value }
    {
        Guard(ManuallyDrop::new(value))
    }

    pub(crate) fn into_inner(self) -> T
        ensures { result ≡ self.field-0.value }
    {
        ManuallyDrop::into_inner(self.into_field())
    }

    fn into_field(self) -> ManuallyDrop<T>
        ensures { result ≡ self.field-0 }
    {
        let field = unsafe { intrinsics::load(&raw const self.0) };
        intrinsics::forget(self);
        field
    }
}

fn finish<T: Finish>(guard: Guard<T>)
    ensures { T-Finish.finish_gives guard.field-0.value }
    total_if { T-Finish.finish-total_if this-call guard.field-0.value }
    panics_only_if { T-Finish.finish-allows this-call guard.field-0.value panic }
{
    guard.into_inner().finish();
}

impl<T: Finish + Drop> Drop for Guard<T> {
    ghost dropped = { λ it. T-Finish.finish_gives it.field-0.value };

    fn drop(&mut self)
        total_if { T-Finish.finish-total_if this-call self.field-0.value }
        panics_only_if { T-Finish.finish-allows this-call self.field-0.value panic }
    {
        finish(unsafe { intrinsics::load(&raw const *self) });
    }
}

impl<T> Deref for Guard<T> {
    type Target = T;

    ghost deref_gives = { λ it target. target ≡ it.field-0.value };

    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for Guard<T> {
    ghost deref_mut_gives = { λ it target. target ≡ it.field-0.value };

    ghost writes_back = { λ _ value after. after.field-0.value ≡ value };

    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}
