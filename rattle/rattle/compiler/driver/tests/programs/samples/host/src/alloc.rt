// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each block has pages of its own.

use crate::intrinsics::retype;
use core::operations::{addr, heap_overflow, map_pages, size_of, unmap_pages};
use core::ptr::NonNull;

const PAGE: usize = 4096;

pub fn allocate<T>(count: usize) -> NonNull<T> {
    unsafe { retype(allocate_bytes(count * size_of::<T>())) }
}

pub unsafe fn deallocate<T>(start: NonNull<T>, count: usize) {
    unsafe { deallocate_bytes(retype(start), count * size_of::<T>()) }
}

#[inline(never)]
fn allocate_bytes(size: usize) -> *mut u8 {
    let block = unsafe { map_pages(in_pages(size)) };
    if unsafe { addr(block) } == 0 {
        unsafe { heap_overflow() };
    }
    block
}

#[inline(never)]
pub(crate) unsafe fn deallocate_bytes(block: *mut u8, size: usize) {
    unsafe { unmap_pages(block, in_pages(size)) }
}

/// An empty block takes a page too.
fn in_pages(size: usize) -> usize {
    (size / PAGE + 1) * PAGE
}
