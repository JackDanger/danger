// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casting raw pointers, which reaches no memory.

use crate::intrinsics;

#[inline]
pub const fn from_ref<T>(item: &T) -> *const T {
    unsafe { intrinsics::retype(item) }
}

/// `with_addr`, for code that is proved.
#[inline]
pub(crate) fn moved_to<T>(pointer: *const T, address: usize) -> *mut T {
    intrinsics::with_addr(pointer, address)
}

impl<T> *const T {
    #[inline]
    pub fn is_null(self) -> bool
        ensures { result ≡ true ↔ self.address ≡ 0 }
    {
        self.addr() == 0
    }

    #[inline]
    pub const fn cast_mut(self) -> *mut T
        ensures { result ≡ self }
    {
        self as *mut T
    }
}

impl<T> *mut T {
    #[inline]
    pub const fn cast_const(self) -> *const T
        ensures { result ≡ self }
    {
        self as *const T
    }
}

#[inline]
pub const fn from_mut<T>(item: &mut T) -> *mut T {
    unsafe { intrinsics::retype(item) }
}
