// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Going from a `&mut` to a raw pointer, and back.

#![total]

ghost { from native.List use get_elem?, set };

pub fn clear(target: &mut u8)
    ensures { target.new ≡ 0 }
{
    unsafe { *(target as *mut u8) = 0 }
}

pub unsafe fn element_mut<'a, T>(all: &'a mut [T], index: usize) -> &'a mut T
    requires { index < length all.old }
    ensures lends { get_elem? all.old index ≡ Some result.old }
    ensures writes_back { all.new ≡ set all.old index result.new }
{
    unsafe { &mut *all.as_mut_ptr().add(index) }
}
