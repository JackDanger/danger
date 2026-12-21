// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An owner as a raw pointer to its value.

use core::mem::offset_of;
use crate::intrinsics;
use crate::sync::ArcInner;
use super::Rc;

impl<T> Rc<T> {
    /// The pointer still counts as an owner. This asks for `Drop`, as `mem::forget` does.
    #[inline]
    pub fn into_raw(this: Rc<T>) -> *const T
    where
        T: Drop,
        ensures* { specs.arc.raw_owner (types.rc-Rc-name T-name) T-name result this-model }
        total_if { ⊤ }
        panics_only_if { ⊥ }
        spec defaults { record { ends = λ _. tt; panics = λ cause. absurd cause } }
    {
        let inner = this.0;
        intrinsics::forget(this);
        let place: *mut ArcInner<T> = unsafe { intrinsics::retype(inner) };
        unsafe { &raw const (*place).value }
    }

    #[inline]
    pub unsafe fn from_raw(value: *const T) -> Rc<T>
        ghost model: { specs.Model }
        requires* { specs.arc.raw_owner (types.rc-Rc-name T-name) T-name value model }
        ensures* { specs.fact (result-model ≡ model) }
    {
        let start = intrinsics::addr(value) - offset_of!(ArcInner<T>, value);
        Rc(unsafe { intrinsics::retype(intrinsics::with_addr(value, start)) })
    }
}
