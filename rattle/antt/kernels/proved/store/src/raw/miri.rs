// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What stands for the system's calls under Miri. Memory is not zeroed, and a reset frees it, so Miri sees each read of a word
//! that was not written and of a node that has ended.
use super::{Arena, Cells, reserve};
use std::alloc::{Layout, alloc, dealloc};

fn layout(len: usize) -> Layout {
    Layout::from_size_align(len, 1 << 12).expect("a size")
}

pub unsafe fn mmap(_: usize, len: usize, _: i32, _: i32, _: i32, _: i64) -> usize {
    if len > 1 << 21 {
        return usize::MAX;
    }
    // SAFETY: no arena is empty.
    unsafe { alloc(layout(len)) }.expose_provenance()
}

pub unsafe fn munmap(at: usize, len: usize) -> i32 {
    // SAFETY: `mmap` gave it, at this size.
    unsafe { dealloc(std::ptr::with_exposed_provenance_mut(at), layout(len)) };
    0
}

pub unsafe fn madvise(_: usize, _: usize, _: i32) -> i32 {
    0
}

pub fn move_away(a: &mut Arena, c: &mut Cells) {
    // SAFETY: the contract passes from the old arena to the new.
    (*a, *c) = unsafe { reserve(a.task == 0, a.size) };
}
