// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bytes that are read as a type.

use crate::intrinsics::{self, MaybeUninit, size_of};

/// It panics if the two types' sizes differ, which only unproved code can see.
#[inline]
pub const unsafe fn transmute<From, To>(value: From) -> To
    ghost model: { specs.Model }
    requires* { specs.fact (specs.size_of From-name ≡ specs.size_of To-name) }
    requires* { specs.recasts From-name To-name value-mir value-model model }
    ensures* { specs.fact (result-model ≡ model) }
{
    assert!(size_of::<From>() == size_of::<To>());
    unsafe { intrinsics::transmute(value) }
}

/// It panics if `To` is the larger type, which only unproved code can see.
#[inline]
pub const unsafe fn transmute_copy<From, To>(value: &From) -> To
    ghost share: { specs.Share }
    ghost bytes: { specs.Bytes }
    ghost model: { specs.Model }
    requires* { specs.fact (specs.size_of To-name ≤ specs.size_of From-name) }
    requires* { specs.bytes_behind value-mir share (specs.size_of To-name) bytes }
    requires* { specs.read_as To-name bytes model }
    ensures* { specs.fact (result-model ≡ model) }
    ensures* { specs.bytes_behind value-mir share (specs.size_of To-name) bytes }
{
    assert!(size_of::<From>() >= size_of::<To>());
    unsafe { intrinsics::load_unaligned(intrinsics::retype(value)) }
}

#[inline]
pub const unsafe fn zeroed<T>() -> T
    ghost model: { specs.Model }
    requires* { specs.zeros_as T-name model }
    ensures* { specs.fact (result-model ≡ model) }
{
    unsafe {
        let mut room: MaybeUninit<T> = intrinsics::uninit();
        intrinsics::fill_bytes(&raw mut room as *mut u8, 0, size_of::<T>());
        intrinsics::load(&raw const room as *const T)
    }
}
