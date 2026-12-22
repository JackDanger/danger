// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has no contract yet. A program that reaches this gets no verdict.
//!
//! `assume_init_read` makes a second owner. `take` and `drop` leave a `&mut` with nothing to give back.

use crate::intrinsics;
use crate::mem::{ManuallyDrop, MaybeUninit};
use crate::ptr;

impl<T> MaybeUninit<T> {
    #[inline]
    pub const fn zeroed() -> Self {
        let mut room = Self::uninit();
        unsafe { ptr::write_bytes(room.as_mut_ptr(), 0, 1) };
        room
    }

    #[inline]
    pub const unsafe fn assume_init_read(&self) -> T {
        unsafe { intrinsics::load(self.as_ptr()) }
    }
}

impl<T> ManuallyDrop<T> {
    pub unsafe fn take(slot: &mut Self) -> T {
        unsafe { intrinsics::load::<T>(&**slot) }
    }

    pub unsafe fn drop(slot: &mut Self)
    where
        T: Drop,
    {
        unsafe { intrinsics::drop_in_place::<T>(&mut **slot) }
    }
}
