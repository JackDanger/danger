// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reaching memory as bytes.

use crate::intrinsics::{self, size_of};
use crate::mem::swap_bytes;

/// Sets every byte of `count` values.
#[inline]
pub const unsafe fn write_bytes<T>(target: *mut T, byte: u8, count: usize)
    requires* { specs.fact (specs.IsSize (count * specs.size_of T-name)) }
    requires* { specs.bytes_at target (count * specs.size_of T-name) }
    ensures* { specs.filled_at target (count * specs.size_of T-name) byte }
{
    unsafe { intrinsics::fill_bytes(target as *mut u8, byte, count * size_of::<T>()) }
}

#[inline]
pub unsafe fn swap_nonoverlapping<T>(one: *mut T, other: *mut T, count: usize)
    ghost models: { List specs.Model × List specs.Model }
    requires { (length models.0 ≡ count) × (length models.1 ≡ count) }
    requires* { specs.values_at T-name one models.0 }
    requires* { specs.values_at T-name other models.1 }
    ensures* { specs.values_at T-name one models.1 }
    ensures* { specs.values_at T-name other models.0 }
{
    let size = count * size_of::<T>();
    if size > 0 {
        unsafe { swap_bytes(one as *mut u8, other as *mut u8, size) }
    }
}

impl<T> *mut T {
    #[inline]
    pub const unsafe fn write_bytes(self, byte: u8, count: usize)
        requires* { specs.fact (specs.IsSize (count * specs.size_of T-name)) }
        requires* { specs.bytes_at self (count * specs.size_of T-name) }
        ensures* { specs.filled_at self (count * specs.size_of T-name) byte }
    {
        unsafe { intrinsics::fill_bytes(self as *mut u8, byte, count * size_of::<T>()) }
    }
}
