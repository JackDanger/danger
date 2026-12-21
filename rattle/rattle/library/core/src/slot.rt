// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Room for values, with no flag that says whether it is full. Only contracts know that.
//!
//! A collection that is built on these can be safe code, and still move its elements as bytes.

pub use crate::slice::slots::{
    clone_from, clone_in_bulk, clones_in_bulk, copy_from, fill, fill_in_bulk, move_from, move_within, values,
    values_mut, with_slots,
};
use crate::intrinsics::{self, MaybeUninit};
use crate::marker::Owns;

/// It has `T`'s size and alignment, and a contract sees an `Option<T>`. It never drops its value.
pub struct Slot<T>(MaybeUninit<T>);

unsafe impl<T> Owns for Slot<T> {
    ghost Value = { Option T };
    ghost decode = { specs.slot_type.decode T-decode };
    ghost agrees = { true };
    ghost definition = { specs.slot_type.definition T-name };
}

unsafe impl<T: Send> Send for Slot<T> {}
unsafe impl<T: Sync> Sync for Slot<T> {}

unsafe impl<#[may_dangle] T> Drop for Slot<T> {
    #[inline]
    fn drop(&mut self);

    #[inline]
    const fn drops_nothing() -> bool {
        true
    }
}

impl<T> Slot<T> {
    #[inline]
    pub const fn put(&mut self, value: T)
        ensures { self.new ≡ Some value }
    {
        unsafe { intrinsics::store(intrinsics::retype(self), value) }
    }

    #[inline]
    pub fn get(&self) -> &T
        requires { specs.slot.IsFull self.now }
        ensures { self.now ≡ Some result.now }
    {
        unsafe { intrinsics::retype(self) }
    }

    #[inline]
    pub const fn get_mut(&mut self) -> &mut T
        requires { specs.slot.IsFull self.old }
        ensures value { self.old ≡ Some result.old }
        ensures writes_back { self.new ≡ Some result.new }
    {
        unsafe { intrinsics::retype(self) }
    }
}

impl<#[may_dangle] T> Slot<T> {
    /// Drops the value where it lies.
    #[inline]
    pub fn clear(&mut self)
    where
        T: Drop,
        requires { specs.slot.IsFull self.old }
        ensures drops { (value : T) → self.old ≡ Some value → T-Drop.dropped value }
        ensures empties { self.new ≡ None }
        total_if { (value : T) → self.old ≡ Some value → T-Drop.drop-total_if this-call value }
        panics_only_if { (value : T) × (self.old ≡ Some value) × T-Drop.drop-allows this-call value panic }
    {
        unsafe { intrinsics::drop_in_place(intrinsics::retype::<_, *mut T>(self)) }
    }

    #[inline]
    pub const fn take(&mut self) -> T
        requires { specs.slot.IsFull self.old }
        ensures value { self.old ≡ Some result }
        ensures empties { self.new ≡ None }
    {
        unsafe { intrinsics::load(intrinsics::retype(self)) }
    }

    /// As `take`, but it reads a small slot at its own type, so a variable that holds it can live in
    /// registers. A second copy of a larger one would only take stack.
    #[inline]
    pub(crate) fn take_whole(&mut self) -> T
        requires { specs.slot.IsFull self.old }
        ensures value { self.old ≡ Some result }
        ensures empties { self.new ≡ None }
    {
        unsafe {
            if intrinsics::size_of::<T>() > 64 {
                return intrinsics::load(intrinsics::retype(self));
            }
            let moved: Slot<T> = intrinsics::load(intrinsics::retype(self));
            let value = intrinsics::load(intrinsics::retype(&raw const moved));
            intrinsics::forget(moved);
            value
        }
    }
}

// ---- Slots side by side

#[inline]
pub fn empty_array<T, const N: usize>() -> [Slot<T>; N]
    ensures { result ≡ specs.slot.vacant N }
{
    unsafe {
        let room: MaybeUninit<[Slot<T>; N]> = intrinsics::uninit();
        intrinsics::transmute(room)
    }
}

#[inline]
pub fn from_array<T, const N: usize>(values: [T; N]) -> [Slot<T>; N]
    ensures { result ≡ specs.slot.filled values }
{
    unsafe { intrinsics::transmute(values) }
}

#[inline]
pub fn take_array<T, const N: usize>(slots: &mut [Slot<T>; N]) -> [T; N]
    requires { specs.slot.AreFull slots.old }
    ensures values { slots.old ≡ specs.slot.filled result }
    ensures empties { slots.new ≡ specs.slot.vacant N }
{
    // This shows the logic that the result has a layout.
    intrinsics::size_of::<[T; 0]>();
    unsafe { intrinsics::load(intrinsics::retype(slots)) }
}

#[inline(always)]
pub(crate) fn fill_array<T, const N: usize>(slots: &mut [Slot<T>; N], values: [T; N])
    ensures { slots.new ≡ specs.slot.filled values }
{
    unsafe { intrinsics::store(intrinsics::retype(slots), values) }
}
