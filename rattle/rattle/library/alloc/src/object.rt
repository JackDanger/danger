// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait object on the heap. `core` has those that are references.

mod calls;
mod iterators;
mod unproved;

pub use core::object::tail;
pub use core::object::{DynDrop, FromSized, MutDyn, PinDyn, RefDyn, Table, align_of_hidden, drop_hidden, size_of_hidden};
pub use unproved::into_parts;

use core::marker::Owns;
use core::ptr::NonNull;
use crate::alloc::{Global, deallocate_bytes};
use crate::boxed::Box;
use crate::intrinsics;

/// `Box<dyn Trait>`
#[lang = "box_dyn"]
pub struct BoxDyn<D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<D> Owns for BoxDyn<D> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.object.box_definition Self-mir D-name };
}

unsafe impl<D: Send> Send for BoxDyn<D> {}

unsafe impl<D: Sync> Sync for BoxDyn<D> {}

impl<D> BoxDyn<D> {
    /// `&*boxed`
    #[lang = "box_dyn_ref"]
    #[inline]
    pub fn as_ref(&self) -> RefDyn<'_, D>
        ensures { result.now ≡ self.now }
    {
        unsafe { RefDyn::from_parts(self.data, self.table) }
    }

    /// `&mut *boxed`
    #[lang = "box_dyn_mut"]
    #[inline]
    pub fn as_mut(&mut self) -> MutDyn<'_, D>
        ensures { result ≡ self }
    {
        unsafe { MutDyn::from_parts(self.data, self.table) }
    }
}

core::to_targets!(|it| it.as_ref(); ['a, D] &'a BoxDyn<D> => RefDyn<'a, D>;);
core::to_targets!(|it| it.as_mut(); ['a, D] &'a mut BoxDyn<D> => MutDyn<'a, D>;);

impl<T, D> FromSized<Box<T>> for BoxDyn<D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { specs.object.Hides };

    #[inline]
    fn from_sized(source: Box<T>, table: Table<T, D>) -> BoxDyn<D> {
        let data = unsafe { Box::into_raw_linear(source) };
        unsafe { BoxDyn { data: intrinsics::retype(data), table: intrinsics::retype(table) } }
    }
}

impl<level m, D: DynDrop<m>> Drop<m> for BoxDyn<D> {
    ghost dropped = { D-Drop.dropped };

    #[inline]
    fn drop(&mut self)
        total_if { DropEnds this-call self }
        panics_only_if { ¬ (DropNeverPanics self) × D-Drop.drop-allows this-call self panic }
    {
        let BoxDyn { data, table } = *self;
        unsafe { intrinsics::drop_from(table, data) };
        unsafe { free(data, table) };
    }
}

/// Frees a box's memory, once a drop or a method that takes `self` has emptied it.
#[lang = "dyn_free"]
#[inline]
pub unsafe fn free(data: NonNull<u8>, table: NonNull<()>)
    spec rows { specs.object.Frees }
{
    let size = unsafe { intrinsics::size_from(table) };
    let align = unsafe { intrinsics::align_from(table) };
    unsafe { deallocate_bytes(intrinsics::retype(data), size, align) }
}

/// As with `core`'s `open_ref`, only the compiler calls this, and its body never runs.
#[lang = "open_box"]
unsafe fn open_box<T, D>(_object: BoxDyn<D>, _alloc: Global) -> Box<T>
    panics_only_if { ⊤ }
{
    core::process::abort()
}
