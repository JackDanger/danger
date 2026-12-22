// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reference whose type is known only by its id.

use super::spelling::Spelled;
use crate::intrinsics;
use crate::marker::Owns;
use crate::ptr::NonNull;

pub struct UnknownRef<'a> {
    data: &'a mut (),
    table: NonNull<()>,
}

unsafe impl<'a> Owns for UnknownRef<'a> {
    ghost Value = { Unit {0} };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.any.ref_definition Self-mir lifetime-a };
}

impl<'a> UnknownRef<'a> {
    #[inline]
    pub(super) fn new<T: Spelled>(value: &'a T) -> UnknownRef<'a> {
        let data = unsafe { intrinsics::retype(value) };
        UnknownRef { data, table: intrinsics::table_of::<T>() }
    }

    #[inline]
    pub(super) fn downcast<T: Spelled>(self) -> Option<&'a T> {
        let UnknownRef { data, table } = self;
        if unsafe { intrinsics::is_same(table, intrinsics::table_of::<T>()) } {
            Some(unsafe { intrinsics::retype(data) })
        } else {
            None
        }
    }
}

pub struct UnknownMut<'a> {
    data: &'a mut (),
    table: NonNull<()>,
}

unsafe impl<'a> Owns for UnknownMut<'a> {
    ghost Value = { Unit {0} };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.any.mut_definition Self-mir lifetime-a };
}

impl<'a> UnknownMut<'a> {
    #[inline]
    pub(super) fn new<T: Spelled>(value: &'a mut T) -> UnknownMut<'a> {
        let data = unsafe { intrinsics::retype(value) };
        UnknownMut { data, table: intrinsics::table_of::<T>() }
    }

    #[inline]
    pub(super) fn downcast<T: Spelled>(self) -> Option<&'a mut T> {
        let UnknownMut { data, table } = self;
        if unsafe { intrinsics::is_same(table, intrinsics::table_of::<T>()) } {
            Some(unsafe { intrinsics::retype(data) })
        } else {
            None
        }
    }
}
