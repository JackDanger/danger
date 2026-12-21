// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value, or a trait object, on the heap.

use crate::alloc::{allocate, deallocate, deallocate_bytes};
use crate::intrinsics::{drop_from, retype, size_from};
use core::object::{DynDrop, FromSized, MutDyn, RefDyn, Table};
use core::operations::{drop_in_place, forget, load, store};
use core::ops::{Deref, DerefMove, DerefMut};
use core::ptr::NonNull;

#[dyn_form(BoxDyn)]
pub struct Box<T>(NonNull<T>);

unsafe impl<T: Send> Send for Box<T> {}

impl<T> Box<T> {
    #[inline]
    pub fn new(value: T) -> Box<T> {
        let place = allocate::<T>(1);
        unsafe { store(place.as_ptr(), value) };
        Box(place)
    }

    #[inline]
    pub fn into_inner(boxed: Box<T>) -> T {
        let place = boxed.0;
        unsafe {
            forget(boxed);
            let value = load::<T>(place.as_ptr());
            deallocate(place, 1);
            value
        }
    }
}

impl<T> Deref for Box<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        unsafe { retype(self.0) }
    }
}

impl<T> DerefMut for Box<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        unsafe { retype(self.0) }
    }
}

impl<T> DerefMove for Box<T> {
    #[inline]
    fn deref_move(self) -> T {
        Box::into_inner(self)
    }
}

impl<T: Drop> Drop for Box<T> {
    #[inline]
    fn drop(&mut self) {
        let place = self.0;
        unsafe {
            drop_in_place::<T>(place.as_ptr());
            deallocate(place, 1);
        }
    }
}

#[lang = "box_dyn"]
pub struct BoxDyn<D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<D: Send> Send for BoxDyn<D> {}

impl<D> BoxDyn<D> {
    #[lang = "box_dyn_ref"]
    #[inline]
    pub fn as_ref(&self) -> RefDyn<'_, D> {
        unsafe { RefDyn::from_parts(self.data, self.table) }
    }

    #[lang = "box_dyn_mut"]
    #[inline]
    pub fn as_mut(&mut self) -> MutDyn<'_, D> {
        unsafe { MutDyn::from_parts(self.data, self.table) }
    }
}

impl<T, D> FromSized<Box<T>> for BoxDyn<D> {
    type Value = T;

    type Bounds = D;

    #[inline]
    fn from_sized(source: Box<T>, table: Table<T, D>) -> BoxDyn<D> {
        let place = source.0;
        unsafe {
            forget(source);
            BoxDyn {
                data: retype(place),
                table: retype(table),
            }
        }
    }
}

impl<D: DynDrop> Drop for BoxDyn<D> {
    #[inline]
    fn drop(&mut self) {
        let BoxDyn { data, table } = *self;
        unsafe {
            drop_from(table, data);
            free(data, table);
        }
    }
}

#[lang = "dyn_free"]
#[inline]
pub unsafe fn free(data: NonNull<u8>, table: NonNull<()>) {
    unsafe { deallocate_bytes(data.as_ptr(), size_from(table)) }
}
