// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making and moving a pointer that isn't null.

use crate::intrinsics::{addr, align_of, retype, size_of, with_addr, wrapping_add, wrapping_mul, wrapping_sub};
use crate::ptr::NonNull;

impl<T> NonNull<T> {
    #[inline]
    pub fn new(pointer: *mut T) -> Option<Self>
        ensures { result ≡ cond (eqb pointer.address 0) None (Some pointer) }
    {
        if pointer.is_null() { None } else { Some(Self::of(pointer)) }
    }

    #[inline]
    fn of(pointer: *mut T) -> Self
        requires { 0 < pointer.address }
        ensures { result ≡ pointer }
    {
        unsafe { retype(pointer) }
    }

    #[inline]
    pub fn from_ref(value: &T) -> Self {
        Self::from(value)
    }

    #[inline]
    pub fn from_mut(value: &mut T) -> Self {
        Self::from(value)
    }

    #[inline]
    pub const fn dangling() -> Self
        ensures* { specs.fact (result.address ≡ specs.align_of T-name) }
    {
        unsafe { retype(with_addr(0 as *const T, align_of::<T>())) }
    }

    #[inline]
    pub(crate) fn address(self) -> usize
        ensures { result ≡ self.address }
    {
        addr::<T>(unsafe { retype(self) })
    }

    #[inline]
    pub const fn cast<U>(self) -> NonNull<U>
        ensures { result ≡ self }
    {
        unsafe { retype(self) }
    }

    #[inline]
    pub const unsafe fn add(self, count: usize) -> Self
        requires* { specs.fact (0 < (specs.addresses.elements_away T-name self (pos count)).address) }
        ensures* { specs.fact (result ≡ specs.addresses.elements_away T-name self (pos count)) }
    {
        let start: *mut T = unsafe { retype(self) };
        unsafe { retype(with_addr(start, wrapping_add(addr(start), wrapping_mul(count, size_of::<T>())))) }
    }

    #[inline]
    pub const unsafe fn sub(self, count: usize) -> Self
        requires* {
            specs.fact (0 < (specs.addresses.elements_away T-name self (specs.int.negated (pos count))).address)
        }
        ensures* {
            specs.fact (result ≡ specs.addresses.elements_away T-name self (specs.int.negated (pos count)))
        }
    {
        let start: *mut T = unsafe { retype(self) };
        unsafe { retype(with_addr(start, wrapping_sub(addr(start), wrapping_mul(count, size_of::<T>())))) }
    }
}
