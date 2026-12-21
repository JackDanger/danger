// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `IoSlice` or an `IoSliceMut` acts as the slice that it stands for.

use core::marker::PhantomData;
use core::mem;
use core::ops::{DerefSlice, DerefSliceMut};
use core::slice::{empty, empty_mut, from_raw_parts, from_raw_parts_mut};
use crate::fmt::{self, Debug, Formatter};
use crate::intrinsics;
use super::{IoSlice, IoSliceMut};

impl DerefSlice for IoSlice<'_> {
    type Elem = u8;

    ghost has_elements = { λ it bytes. bytes ≡ it };

    #[inline]
    fn deref(&self) -> &[u8] {
        to_slice(*self)
    }
}

impl DerefSlice for IoSliceMut<'_> {
    type Elem = u8;

    ghost has_elements = { λ it bytes. bytes ≡ it.old };

    #[inline]
    fn deref(&self) -> &[u8] {
        to_slice(share(self))
    }
}

impl DerefSliceMut for IoSliceMut<'_> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u8] {
        to_mut_slice(reborrow(self))
    }
}

impl<'a> IoSlice<'a> {
    /// Leaves out so many bytes at the start.
    pub fn advance(&mut self, count: usize)
        ensures { self.new ≡ drop count self.old }
        panics_only_if { length self.old < count }
    {
        let bytes = to_slice(*self);
        if count > bytes.len() {
            too_far();
        }
        *self = IoSlice::new(bytes.split_at(count).1);
    }
}

impl<'a> IoSliceMut<'a> {
    /// Leaves out so many bytes at the start.
    pub fn advance(&mut self, count: usize)
        ensures before { self.new.old ≡ drop count self.old.old }
        ensures after { self.old.new ≡ take count self.old.old ++ self.new.new }
        panics_only_if { length self.old.old < count }
    {
        let buffer = to_mut_slice(mem::replace(self, IoSliceMut::new(empty_mut())));
        if count > buffer.len() {
            too_far();
        }
        *self = IoSliceMut::new(buffer.split_at_mut(count).1);
    }
}

macro_rules! either_slice {
    ($($Slice:ident)*) => {$(
        impl<'a> $Slice<'a> {
            /// Leaves out so many bytes at the start of a list, and each buffer that they use up.
            /// It panics if the list has fewer.
            #[partial]
            pub fn advance_slices(buffers: &mut &mut [$Slice<'a>], mut count: usize) {
                let mut rest = mem::take(buffers);
                while rest.len() > 0 {
                    let size = rest[0].len();
                    if count < size {
                        rest[0].advance(mem::take(&mut count));
                        break;
                    }
                    count -= size;
                    rest = rest.split_at_mut(1).1;
                }
                if count > 0 {
                    too_far();
                }
                *buffers = rest;
            }
        }

        impl Debug for $Slice<'_> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                Debug::fmt(&DerefSlice::deref(self), f)
            }
        }
    )*};
}

either_slice!(IoSlice IoSliceMut);

fn too_far() -> !
    ensures { ⊥ }
    panics_only_if { ⊤ }
{
    core::panicking::abort("advanced past the end of the buffers")
}

#[inline]
fn to_slice<'a>(item: IoSlice<'a>) -> &'a [u8]
    ensures { result.now ≡ item }
{
    if size_of(item) == 0 {
        empty()
    } else {
        to_filled(item)
    }
}

#[inline]
fn to_mut_slice<'a>(item: IoSliceMut<'a>) -> &'a mut [u8]
    ensures { (result.old ≡ item.old) × (result.new ≡ item.new) }
{
    if size_of(share(&item)) == 0 {
        empty_mut()
    } else {
        to_filled_mut(item)
    }
}

// ---- The steps that are proved by hand

#[inline]
fn size_of<'a>(item: IoSlice<'a>) -> usize
    ensures { result ≡ length item }
{
    item.size
}

/// An empty one has lost its address.
#[inline]
fn to_filled<'a>(item: IoSlice<'a>) -> &'a [u8]
    requires { 0 < length item }
    ensures { result.now ≡ item }
{
    unsafe { from_raw_parts(item.start as *const u8, item.size) }
}

#[inline]
fn to_filled_mut<'a>(item: IoSliceMut<'a>) -> &'a mut [u8]
    requires { 0 < length item.old }
    ensures { result ≡ item }
{
    let start = item.start as *mut u8;
    let size = item.size;
    intrinsics::forget(item);
    unsafe { from_raw_parts_mut(start, size) }
}

#[inline]
fn share<'a, 'b>(item: &'b IoSliceMut<'a>) -> IoSlice<'b>
    ensures { result ≡ item.now.old }
{
    IoSlice {
        start: item.start as *const PhantomData<&'b [u8]>,
        size: item.size,
    }
}

#[inline]
fn reborrow<'a, 'b>(item: &'b mut IoSliceMut<'a>) -> IoSliceMut<'b>
    ensures { (result.old ≡ item.old.old) × (item.new.old ≡ result.new) }
{
    IoSliceMut {
        start: item.start,
        size: item.size,
    }
}
