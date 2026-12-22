// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proved callers of the unaligned accesses and of `swap`.

#![total]

use core::ptr;

pub unsafe fn there_and_back<T>(target: *mut T, value: T) -> T
    requires* { specs.bytes_at target (specs.size_of T-name) }
    ensures { result ≡ value }
    ensures* { specs.bytes_at target (specs.size_of T-name) }
{
    unsafe {
        ptr::write_unaligned(target, value);
        ptr::read_unaligned(target)
    }
}

pub unsafe fn swap_two<T>(one: *mut T, other: *mut T)
    ghost models: { specs.Model × specs.Model }
    requires* { specs.value_at T-name one models.0 }
    requires* { specs.value_at T-name other models.1 }
    ensures* { specs.value_at T-name one models.1 }
    ensures* { specs.value_at T-name other models.0 }
{
    unsafe { ptr::swap(one, other) }
}

pub unsafe fn swap_with_itself<T>(place: *mut T)
    ghost model: { specs.Model }
    requires* { specs.value_at T-name place model }
    ensures* { specs.value_at T-name place model }
{
    unsafe { ptr::swap(place, place) }
}
