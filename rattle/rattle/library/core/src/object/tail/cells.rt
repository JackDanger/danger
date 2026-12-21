// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This crate's cells, and the step from a cell to one that it wraps.

use crate::cell::RefCell;
use crate::intrinsics;
use crate::object::DynDrop;
use super::{FromSizedCell, RefTail, Tail};

impl<T, D: DynDrop> Tail<T, T, D, (), D> {
    /// For a value in no cell. A `dyn` has no size, so as `O` it only gives the markers.
    #[inline]
    pub fn plain() -> Self
        ensures { result.cell ≡ result.value }
    {
        unsafe { Tail::new() }
    }
}

/// The bound shows that `D` is a `dyn`, and so has no size.
impl<T, D: DynDrop> FromSizedCell<RefCell<T>> for RefCell<D> {
    type Value = T;
    type Bounds = D;
    type Outer = ();

    #[inline]
    fn tail() -> Tail<RefCell<T>, T, D, Self, ()> {
        unsafe { Tail::new() }
    }
}

impl<'a, #[may_dangle] D, #[may_dangle] C> RefTail<'a, D, C> {
    /// The cell that is this one's only field.
    #[inline]
    pub unsafe fn only_field<#[may_dangle] I>(self) -> RefTail<'a, D, I>
        spec rows { specs.tail.Only (specs.dyn_guard.keeps_words self-source.name result-source.name) }
    {
        RefTail {
            data: unsafe { intrinsics::retype(self.data) },
            table: self.table,
        }
    }
}
