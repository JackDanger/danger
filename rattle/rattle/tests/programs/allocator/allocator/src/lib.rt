// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An allocator's contract owns memory, so a client that is generic over one can't free a block twice.

#![total]

use core::ptr::NonNull;
use std::alloc;

pub trait Allocator<level l> logic l {
    /// How long its blocks are lent. An arena would take them back when this ends.
    ghost life: { Self → specs.Lifetime };
    /// What it takes to free a block, besides its bytes.
    ghost may_free: { Self → specs.OfBlocks {l} };

    fn allocate(&self, size: usize) -> Option<NonNull<u8>>
        requires { 0 < size }
        ensures* { specs.if_some result (specs.block (life self.now) (may_free self.now) size) };

    unsafe fn deallocate(&self, start: NonNull<u8>, size: usize)
        requires* { specs.block (life self.now) (may_free self.now) size (specs.pointer start-model) };
}

/// core's heap.
#[derive(Clone, Copy)]
pub struct Global;

impl Allocator for Global {
    ghost life = { λ _. [] };
    ghost may_free = { λ _. specs.from_the_heap };

    fn allocate(&self, size: usize) -> Option<NonNull<u8>> {
        Some(alloc::allocate(size))
    }

    unsafe fn deallocate(&self, start: NonNull<u8>, size: usize) {
        unsafe { alloc::deallocate(start, size) }
    }
}

impl<A: Allocator> Allocator for &A {
    ghost life = { λ it. A-Allocator.life it.now };
    ghost may_free = { λ it. A-Allocator.may_free it.now };

    fn allocate(&self, size: usize) -> Option<NonNull<u8>> {
        A::allocate(*self, size)
    }

    unsafe fn deallocate(&self, start: NonNull<u8>, size: usize) {
        unsafe { A::deallocate(*self, start, size) }
    }
}

/// Whether the allocator had room. The block is given back.
pub fn has_room<A: Allocator>(allocator: &A, size: usize) -> bool
    requires { 0 < size }
{
    let answer = allocator.allocate(size);
    let Some(start) = answer else {
        return false;
    };
    unsafe { allocator.deallocate(start, size) };
    true
}

/// The same, through a table.
#[partial]
pub fn fits_in_dyn<level l>(heap: &dyn Allocator<l>, size: usize) -> bool
    logic l
    requires positive { 0 < size }
    requires carried { specs.AreCarried {l} dyn-Allocator.life dyn-Allocator.may_free }
{
    let answer = heap.allocate(size);
    let Some(start) = answer else {
        return false;
    };
    unsafe { heap.deallocate(start, size) };
    true
}

#[partial]
pub fn fits_in_heap(size: usize) -> bool
    requires { 0 < size }
{
    let heap = Global;
    fits_in_dyn(&heap, size)
}
