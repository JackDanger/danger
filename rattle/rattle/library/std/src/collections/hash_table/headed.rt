// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A header and some bytes, in one block on the heap.

use crate::alloc::{deallocate_bytes, try_allocate_bytes};
use crate::intrinsics::{
    addr, align_of, fill_bytes, forget, retype, select, size_of, store, with_addr,
};
use core::marker::Owns;
use core::slice::{from_raw_parts, from_raw_parts_mut};

/// It takes one word, since its owner knows how many bytes it has. So a drop leaks the block, and the owner calls
/// `free`.
pub(super) struct Headed<H> {
    /// It is null if there is no block.
    start: *mut H,
}

unsafe impl<H> Owns for Headed<H> {
    ghost Value = { specs.headed.Parts H };
    ghost decode = { specs.headed.decode H-decode };
    ghost definition = { specs.headed.definition Self-mir H-name };
}

unsafe impl<H: Send> Send for Headed<H> {}

unsafe impl<H: Sync> Sync for Headed<H> {}

unsafe impl<#[may_dangle] H> Drop for Headed<H> {
    #[inline]
    fn drop(&mut self);
}

impl<#[may_dangle] H> Headed<H> {
    #[inline(always)]
    pub(super) const fn none() -> Headed<H>
        ensures { result.bytes ≡ [] }
    {
        Headed { start: 0 as *mut H }
    }

    /// It is none if there is no memory.
    #[inline(always)]
    pub(super) fn zeroed(header: H, len: usize) -> Headed<H>
    where
        H: Copy,
        requires { 0 < len × 2 * len < 2 ^ usize_bits }
        ensures { 0 < length result.bytes → (result.header ≡ header) × (result.bytes ≡ specs.vec.replicate len 0) }
    {
        // The proof owns the bytes as an array, and this shows it that arrays of bytes have a layout.
        size_of::<[u8; 0]>();

        let offset = size_of::<H>();
        let start = try_allocate_bytes(offset + len, align_of::<H>());
        if addr(start) == 0 {
            return Headed { start: 0 as *mut H };
        }

        unsafe {
            store(start as *mut H, header);
            fill_bytes(with_addr(start, addr(start) + offset), 0, len);
        }
        Headed {
            start: start as *mut H,
        }
    }

    #[inline(always)]
    pub(super) fn free(self, len: usize)
        requires { 0 < len × (len ≡ length self.bytes) }
    {
        let start = self.start as *mut u8;
        forget(self);
        unsafe { deallocate_bytes(start, size_of::<H>() + len, align_of::<H>()) }
    }

    #[inline(always)]
    pub(super) fn is_none(&self) -> bool
        ensures { result ≡ eqb (length self.now.bytes) 0 }
    {
        addr(self.start) == 0
    }

    #[inline(always)]
    pub(super) fn header(&self) -> &H
        requires { 0 < length self.now.bytes }
        ensures { result.now ≡ self.now.header }
    {
        unsafe { retype(self.start) }
    }

    #[inline(always)]
    pub(super) fn bytes(&self, len: usize) -> &[u8]
        requires { 0 < length self.now.bytes → len ≡ length self.now.bytes }
        ensures { result.now ≡ self.now.bytes }
    {
        let start = self.start as *const u8;
        let address = addr(start);
        let is_none = address == 0;
        let offset = bytes_offset(size_of::<H>(), is_none);

        // A dev build removes a `select` that nothing reads, but would keep a branch.
        let len = select(is_none, 0, len);
        unsafe { from_raw_parts(with_addr(start, address + offset), len) }
    }

    #[inline(always)]
    pub(super) fn parts_mut(&mut self, len: usize) -> (&mut H, &mut [u8])
        requires { 0 < len × (len ≡ length self.old.bytes) }
        ensures before { (result.0.old ≡ self.old.header) × (result.1.old ≡ self.old.bytes) }
        ensures after { (self.new.header ≡ result.0.new) × (self.new.bytes ≡ result.1.new) }
    {
        let start = self.start as *mut u8;
        unsafe {
            (
                retype(start),
                from_raw_parts_mut(with_addr(start, addr(start) + size_of::<H>()), len),
            )
        }
    }
}

/// Where the bytes start. With no block they are an empty slice, which can't start at null.
#[inline(always)]
fn bytes_offset(header_size: usize, is_none: bool) -> usize
    ensures { result ≡ cond (eqb header_size 0) (cond is_none 1 0) header_size }
{
    if header_size == 0 {
        is_none as usize
    } else {
        header_size
    }
}
