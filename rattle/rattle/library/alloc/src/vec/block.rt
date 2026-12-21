// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector's buffer on its own.
//!
//! A `size_of` whose result isn't used shows the logic that the type has a layout.

use core::marker::Owns;
use core::mem;
use core::ptr::NonNull;
use core::slice;
use core::slot::Slot;
use crate::alloc::{AllocError, Global, allocate, deallocate, max_count, try_reallocate_bytes};
use crate::intrinsics;
use crate::vec::buffer::dangling_address;
use crate::vec::{Header, Vec};

/// A block of slots on the heap, in two words. A contract sees their list. It never drops a value.
pub struct Slots<T> {
    start: NonNull<Slot<T>>,
    capacity: usize,
}

unsafe impl<T> Owns for Slots<T> {
    ghost Value = { List (Option T) };
    ghost decode = { specs.vec.decode_list (specs.slots.decode T-decode) };
    ghost agrees = { true };
    ghost facts = { λ slots. specs.vec.All {0} (specs.slot.contents slots) T-facts };
    ghost definition = { specs.slots.definition Self-mir T-name };
}

unsafe impl<T: Send> Send for Slots<T> {}
unsafe impl<T: Sync> Sync for Slots<T> {}

unsafe impl<#[may_dangle] T> Drop for Slots<T> {
    fn drop(&mut self) {
        unsafe { deallocate_if_any::<T>(intrinsics::retype(self.start), self.capacity) }
    }
}

#[inline]
unsafe fn deallocate_if_any<#[may_dangle] T>(start: NonNull<T>, count: usize)
    requires* { specs.rooms_at T-name start count }
    requires* { specs.vec.allocation_if_any T-name start count }
{
    if count == 0 {
        return;
    }
    unsafe { deallocate(start, count) }
}

impl<T> Slots<T> {
    pub fn try_with_capacity(capacity: usize) -> Result<Slots<T>, AllocError>
        ensures { (slots : List (Option T)) → result ≡ Ok slots → slots ≡ specs.slot.vacant capacity }
    {
        // A refusal leaves the capacity at 0.
        let mut values = Vec::new();
        let _ = values.set_capacity(capacity);

        let slots = Slots::from_vec(values);
        if slots.capacity() == capacity { Ok(slots) } else { Err(AllocError) }
    }

    /// Adds empty slots, in place if the allocator can.
    #[inline(never)]
    pub fn try_grow(&mut self, capacity: usize) -> Result<(), AllocError>
        requires { length self.old ≤ capacity }
        ensures {
            elim result [
                | Ok _ ↦ self.new ≡ self.old ++ specs.slot.vacant (capacity - length self.old)
                | Err _ ↦ self.new ≡ self.old
            ]
        }
    {
        *self = mem::replace(self, Slots::new()).grown(capacity);
        if self.capacity() == capacity {
            Ok(())
        } else {
            Err(AllocError)
        }
    }

    /// If there is no memory, it gives the slots as they were.
    #[inline]
    fn grown(self, capacity: usize) -> Slots<T>
        requires { length self ≤ capacity }
        ensures { (result ≡ self) ⊎ (result ≡ self ++ specs.slot.vacant (capacity - length self)) }
    {
        if capacity > max_count::<T>() {
            return self;
        }
        let start = self.start;
        let old_capacity = self.capacity;
        let size = intrinsics::size_of::<Slot<T>>();
        let align = intrinsics::align_of::<Slot<T>>();

        let block = unsafe { intrinsics::retype(start) };
        let moved = unsafe {
            try_reallocate_bytes(block, old_capacity * size, capacity * size, align)
        };
        if intrinsics::addr(moved) == 0 {
            return self;
        }
        intrinsics::forget(self);
        Slots {
            start: unsafe { intrinsics::retype(moved) },
            capacity,
        }
    }

    /// Its elements come first, and the rest of its capacity is empty.
    pub fn from_vec(values: Vec<T>) -> Slots<T>
        ensures {
            result ≡ specs.slot.filled values ++ specs.slot.vacant (length result - length values)
        }
    {
        let buffer = values.header.buffer;
        let capacity = values.header.capacity;
        intrinsics::forget(values);

        intrinsics::size_of::<Slot<T>>();
        Slots { start: unsafe { intrinsics::retype(buffer) }, capacity }
    }

    #[inline]
    pub fn as_slice(&self) -> &[Slot<T>]
        ensures { result.now ≡ self.now }
    {
        unsafe { slice::from_raw_parts(intrinsics::retype(self.start), self.capacity) }
    }

    #[inline]
    pub fn put(&mut self, index: usize, value: T)
        requires { index < length self.old }
        ensures { self.new ≡ specs.slot.set self.old index (Some value) }
    {
        self.as_mut_slice()[index].put(value)
    }

    #[inline]
    pub fn at(&self, index: usize) -> &T
        requires { specs.slot.IsFullAt self.now index }
        ensures { specs.slot.get_elem? self.now index ≡ Some (Some result.now) }
    {
        self.as_slice()[index].get()
    }

    #[inline]
    pub fn at_mut(&mut self, index: usize) -> &mut T
        requires { specs.slot.IsFullAt self.old index }
        ensures value { specs.slot.get_elem? self.old index ≡ Some (Some result.old) }
        ensures writes_back { self.new ≡ specs.slot.set self.old index (Some result.new) }
    {
        self.as_mut_slice()[index].get_mut()
    }
}

impl<#[may_dangle] T> Slots<T> {
    #[inline]
    pub const fn new() -> Slots<T>
        ensures { result ≡ [] }
    {
        let address = dangling_address::<T>();
        let start = unsafe { intrinsics::retype(intrinsics::with_addr(0 as *const u8, address)) };
        Slots { start, capacity: 0 }
    }

    pub const fn with_capacity(capacity: usize) -> Slots<T>
        ensures { result ≡ specs.slot.vacant capacity }
    {
        let buffer = allocate::<T>(capacity);
        intrinsics::size_of::<Slot<T>>();
        Slots { start: unsafe { intrinsics::retype(buffer) }, capacity }
    }

    #[inline]
    pub fn capacity(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.capacity
    }

    /// Any value after the first `len` leaks.
    pub fn into_vec(self, len: usize) -> Vec<T>
        requires inside { len ≤ length self }
        requires full { specs.slot.AreFull (take len self) }
        ensures { take len self ≡ specs.slot.filled result }
    {
        let start = self.start;
        let capacity = self.capacity;
        intrinsics::forget(self);

        Vec { header: Header { buffer: unsafe { intrinsics::retype(start) }, capacity, len }, alloc: Global }
    }

    /// Its values leak.
    #[inline]
    pub fn vacated(self) -> Slots<T>
        ensures { result ≡ specs.slot.vacant (length self) }
    {
        self
    }

    #[inline]
    pub fn take(&mut self, index: usize) -> T
        requires { specs.slot.IsFullAt self.old index }
        ensures value { specs.slot.get_elem? self.old index ≡ Some (Some result) }
        ensures empties { self.new ≡ specs.slot.set self.old index None }
    {
        self.as_mut_slice()[index].take()
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [Slot<T>]
        ensures before { result.old ≡ self.old }
        ensures after { self.new ≡ result.new }
    {
        intrinsics::size_of::<[Slot<T>; 0]>();
        unsafe { slice::from_raw_parts_mut(intrinsics::retype(self.start), self.capacity) }
    }
}
