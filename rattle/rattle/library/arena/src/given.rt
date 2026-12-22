// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An arena over a block that no allocator gave.

use crate::{Arena, Cursor};
use core::alloc::{AllocError, Allocator};
use core::cell::UnsafeCell;
use core::marker::{Owns, PhantomData};
use core::operations::{addr, with_addr};

impl Arena<NoParent> {
    /// It keeps the bytes for good, so dropping it gives nothing back.
    pub unsafe fn from_block(start: *mut u8, size: usize) -> Arena<NoParent>
        requires* { specs.given.block start size }
    {
        let top = unsafe { with_addr(start, addr(start) + size) };
        Arena { cursor: Cursor { start, top: UnsafeCell::new(top), ledger: PhantomData }, size, parent: NoParent }
    }
}

/// It refuses every request.
#[derive(Drop)]
pub struct NoParent;

unsafe impl Owns for NoParent {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.given.definition Self-mir };
}

unsafe impl Allocator for NoParent {
    ghost heap = { λ model. model };
    ghost Extra = { specs.Nothing };

    fn allocate(&self, _size: usize, _align: usize) -> Result<*mut u8, AllocError> {
        Err(AllocError)
    }

    unsafe fn deallocate(&self, _block: *mut u8, _size: usize, _align: usize) {}

    fn allocate_zeroed(&self, _size: usize, _align: usize) -> Result<*mut u8, AllocError> {
        Err(AllocError)
    }

    unsafe fn reallocate(&self, _block: *mut u8, _size: usize, _new: usize, _align: usize) -> Result<*mut u8, AllocError> {
        Err(AllocError)
    }
}
