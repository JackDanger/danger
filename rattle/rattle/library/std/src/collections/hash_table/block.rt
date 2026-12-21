// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table's memory: two counts, and then its bytes.

use super::WINDOW;
use super::headed::Headed;
use crate::alloc::{AllocError, out_of_memory};
use core::marker::Model;
use core::mem;
use core::slice::fill_bytes;

#[derive(Clone, Copy)]
pub(super) struct Counts {
    pub(super) len: usize,
    pub(super) capacity: usize,
}

pub(super) struct Block {
    /// It is none if the table has no slots.
    memory: Headed<Counts>,
    /// The last home, which is one less than a power of two. It gives the memory's size.
    mask: usize,

    ghost is_sized: { (memory.bytes ≡ []) ⊎ (length memory.bytes ≡ specs.window.size_for mask) },
    ghost fits: { 4 * mask < 2 ^ usize_bits × specs.window.IsMask mask },
}

impl Model for Block {
    ghost Value = { specs.table.Table };
    ghost Block = {
        λ memory mask. record {
            mask = mask;
            len = cond (eqb (length memory.bytes) 0) 0 memory.header.len;
            capacity = cond (eqb (length memory.bytes) 0) 0 memory.header.capacity;
            bytes = memory.bytes;
        }
    };
}

/// How many bytes the windows, the count of marks and the marks take.
#[inline(always)]
fn size_for(mask: usize) -> usize
    requires { 4 * mask < 2 ^ usize_bits × specs.window.IsMask mask }
    ensures { result ≡ specs.window.size_for mask }
{
    // A small table has no count. With a longer formula, a dev build wouldn't inline `bytes` into a search.
    mask + WINDOW + (mask & 8) + (mask + 1 >> 3)
}

impl Drop for Block {
    #[inline]
    fn drop(&mut self) {
        if !self.memory.is_none() {
            free(mem::replace(&mut self.memory, Headed::none()), self.mask);
        }
    }
}

#[inline(never)]
fn free(memory: Headed<Counts>, mask: usize)
    requires { 4 * mask < 2 ^ usize_bits × specs.window.IsMask mask }
    requires is_sized { length memory.bytes ≡ specs.window.size_for mask }
{
    memory.free(size_for(mask));
}

impl Clone for Block {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    #[inline(never)]
    fn clone(&self) -> Block {
        let (mask, size) = (self.mask, size_for(self.mask));
        if self.memory.is_none() {
            return Block {
                memory: Headed::none(),
                mask,
            };
        }
        let mut memory = Headed::zeroed(*self.memory.header(), size);
        if memory.is_none() {
            out_of_memory();
        }
        memory
            .parts_mut(size)
            .1
            .copy_from_slice(self.memory.bytes(size));
        Block { memory, mask }
    }
}

impl Block {
    #[inline(always)]
    pub(super) const fn none() -> Block
        ensures { result ≡ specs.table.no_table }
    {
        Block {
            memory: Headed::none(),
            mask: 0,
        }
    }

    #[inline(always)]
    pub(super) fn try_zeroed(mask: usize) -> Result<Block, AllocError>
        requires { specs.window.IsMask mask }
        ensures {
            (block : _) → result ≡ Ok block
            → block ≡ record { mask = mask; len = 0; capacity = 0; bytes = specs.vec.replicate (specs.window.size_for mask) 0 }
        }
    {
        if mask > !0 >> 2 {
            return Err(AllocError);
        }
        let memory = Headed::zeroed(
            Counts {
                len: 0,
                capacity: 0,
            },
            size_for(mask),
        );
        if memory.is_none() {
            return Err(AllocError);
        }
        Ok(Block { memory, mask })
    }

    #[inline(always)]
    pub(super) fn is_none(&self) -> bool
        ensures { result ≡ eqb (length self.now.bytes) 0 }
    {
        self.memory.is_none()
    }

    #[inline(always)]
    pub(super) fn bytes(&self) -> &[u8]
        ensures { result.now ≡ self.now.bytes }
    {
        self.memory.bytes(size_for(self.mask))
    }

    #[inline(always)]
    pub(super) fn mask(&self) -> usize
        ensures { result ≡ self.now.mask }
        ensures fits { 4 * result < 2 ^ usize_bits }
    {
        self.mask
    }

    // ---- For a block that isn't none

    #[inline(always)]
    pub(super) fn zero(&mut self)
        requires { specs.table.HasBlock self.old }
        ensures { self.new ≡ record self.old { len = 0; capacity = 0; bytes = specs.vec.replicate (length self.old.bytes) 0 } }
    {
        let (counts, bytes) = self.parts_mut();
        *counts = Counts {
            len: 0,
            capacity: 0,
        };
        fill_bytes(bytes, 0);
    }

    #[inline(always)]
    pub(super) fn counts(&self) -> &Counts
        requires { specs.table.HasBlock self.now }
        ensures { (result.now.len ≡ self.now.len) × (result.now.capacity ≡ self.now.capacity) }
    {
        self.memory.header()
    }

    #[inline(always)]
    pub(super) fn parts_mut(&mut self) -> (&mut Counts, &mut [u8])
        requires { specs.table.HasBlock self.old }
        ensures counts { (result.0.old.len ≡ self.old.len) × (result.0.old.capacity ≡ self.old.capacity) }
        ensures bytes { result.1.old ≡ self.old.bytes }
        ensures writes_back {
            self.new ≡ record self.old { len = result.0.new.len; capacity = result.0.new.capacity; bytes = result.1.new }
        }
    {
        self.memory.parts_mut(size_for(self.mask))
    }
}
