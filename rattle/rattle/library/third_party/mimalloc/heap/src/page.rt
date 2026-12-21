// ----------------------------------------------------------------------------
// Copyright (c) 2018, Microsoft Research, Daan Leijen
// This is free software; you can redistribute it and/or modify it under the
// terms of the MIT license. A copy of the license can be found in the file
// "LICENSE" at the root of this distribution.
// -----------------------------------------------------------------------------
// Modified by Anthropic, 2026-12-14

//! A page holds blocks of one size, and has three lists of free ones.

mod remote;
mod word;

pub use remote::{collect, count_in, count_out, free_counted, free_remote, mark_full, out, unmark_full};
pub use word::{had_count, is_in_doubt};

use crate::queue::Link;
use crate::stack::Block;
use core::operations;

/// A page gains the blocks that start before the next multiple of this, so linking them touches one of the host's pages.
const EXTENSION: usize = 4096;

#[repr(C)]
pub struct Page {
    pub link: Link,

    /// The owner allocates from this and frees to it, so it reuses a block while that is in the cache.
    pub free: *mut Block,

    /// Of the blocks cut so far, how many are on neither of the owner's lists.
    pub used: usize,

    /// The owner moves here what other threads freed, for when `free` runs out.
    pub local_free: *mut Block,

    /// How many blocks it has.
    pub capacity: usize,

    /// The block that was delayed. `thread_free` then ends with it, and not at the segment's start.
    pub delayed: *mut Block,

    /// Where a full page's next free goes.
    pub delayed_top: *mut *mut Block,

    // What other threads use starts here, away from the cache line that an allocation writes.
    /// The id of the heap that has it in a queue, or 0.
    pub owner: usize,

    /// Other threads free to this. `word.rt` says what it holds.
    pub thread_free: usize,

    pub start: *mut u8,
    pub block_size: usize,

    /// How many blocks would fit.
    pub reserved: usize,

    pub bin: usize,
    pub is_full: bool,
    pub in_use: bool,

    /// Whether the unused end is still the host's zeros.
    pub is_new: bool,

    /// Whether it had no blocks when its heap got it. With no heap: whether it was full when it was given up.
    pub was_free: bool,

    /// Whether a heap has it, as far as the segment's holder knows.
    pub is_held: bool,

    /// No code uses this. The proof lends it out, so that an address tells which page has it.
    pub name: bool,

    /// A heap hands it back to the segment's holder through this.
    pub back: usize,
}

/// No heap has this id.
pub const NO_OWNER: usize = 0;

#[inline]
pub unsafe fn owner(page: *mut Page) -> usize
    ghost p: { specs.Page }
    ghost i: { ℕ }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.words p }
    requires* { specs.permit p i }
    ensures* { specs.may_have p result }
    ensures* { specs.permit p i }
{
    unsafe { operations::atomic_load(&raw const (*page).owner) }
}

pub unsafe fn set_owner(page: *mut Page, owner: usize)
    ghost p: { specs.Page }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.words p }
    requires* { specs.some_blocks p }
    requires* { specs.may_have p owner }
    ensures* { specs.some_blocks p }
{
    unsafe { operations::atomic_store(&raw mut (*page).owner, owner) }
}

/// It has no blocks yet, and no owner.
pub unsafe fn init(page: *mut Page, size: usize, block_size: usize, bin: usize)
    ghost p: { specs.Page }
    requires { (size ≡ specs.room_in p.segment p.index) × (block_size ≡ p.block_size) × (bin ≡ p.bin) }
    requires* { specs.fact (specs.IsPage p × (page ≡ specs.page_at p)) }
    requires* { specs.blank p.segment p.index }
    ensures* { specs.started p.segment p.index bin }
{
    unsafe {
        (*page).free = 0 as *mut Block;
        (*page).used = 0;
        (*page).local_free = 0 as *mut Block;
        (*page).capacity = 0;
        (*page).owner = NO_OWNER;
        (*page).thread_free = 0;
        (*page).block_size = block_size;
        (*page).reserved = size / block_size;
        (*page).bin = bin;
        (*page).is_full = false;
        (*page).was_free = false;
    }
}

#[inline]
pub unsafe fn was_free(page: *mut Page) -> bool
    ghost p: { specs.Page }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.living p }
    ensures* { specs.living p }
{
    unsafe { (*page).was_free }
}

pub unsafe fn set_was_free(page: *mut Page, was_free: bool)
    ghost p: { specs.Page }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.living p }
    ensures* { specs.living p }
{
    unsafe { (*page).was_free = was_free }
}

/// Whether it was lent with no blocks. It is blank again.
pub unsafe fn clear(page: *mut Page) -> bool
    ghost p: { specs.Page }
    ghost bin: { ℕ }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.empty_page p bin }
    ensures* { specs.blank p.segment p.index }
    ensures* { specs.ended p }
{
    unsafe {
        (*page).is_new = false;
        (*page).was_free
    }
}

/// This is null if `free` is empty.
#[inline]
pub unsafe fn pop(page: *mut Page) -> *mut Block
    ghost p: { specs.Page }
    ghost used: { ℕ }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.blocks p used }
    ensures* { specs.popped p used result }
{
    unsafe {
        let block = (*page).free;
        if operations::addr(block) != 0 {
            (*page).free = (*block).next;
            (*page).used += 1;
        }
        block
    }
}

#[inline]
pub unsafe fn free_local(page: *mut Page, block: *mut Block)
    ghost p: { specs.Page }
    ghost i: { ℕ }
    requires* { specs.fact ((page ≡ specs.page_at p) × (block ≡ specs.block_at p i)) }
    requires* { specs.some_blocks p }
    requires* { specs.whole_block p i }
    ensures* { specs.some_blocks p }
{
    unsafe {
        (*block).next = (*page).free;
        (*page).free = block;
        (*page).used -= 1;
    }
}

/// Cuts more blocks from the unused end if `free` is empty.
pub unsafe fn extend(page: *mut Page)
    ghost p: { specs.Page }
    ghost used: { ℕ }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.blocks p used }
    ensures* { specs.blocks p used }
{
    unsafe {
        if operations::addr((*page).free) != 0 {
            return;
        }
        let size = (*page).block_size;
        let start = (*page).start;
        let first = (*page).capacity;
        let next = operations::addr(start) + first * size;
        let mut left = (EXTENSION - 1 - next % EXTENSION) / size + 1;
        let room = (*page).reserved - first;
        if room < left {
            left = room;
        }
        (*page).capacity = first + left;

        // The last goes in first, so that addresses rise along the list.
        while left > 0 {
            left -= 1;
            let block = operations::with_addr(start, operations::addr(start) + (first + left) * size) as *mut Block;
            (*block).next = (*page).free;
            (*page).free = block;
        }
    }
}

/// A block from the unused end, if that is still zeros. This is null if it isn't, or if a freed block is ready.
pub unsafe fn cut_zeros(page: *mut Page) -> *mut u8
    ghost p: { specs.Page }
    ghost used: { ℕ }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.blocks p used }
    ensures* { specs.cut p used result }
{
    unsafe {
        if !(*page).is_new {
            return 0 as *mut u8;
        }
        if operations::addr((*page).free) != 0 {
            return 0 as *mut u8;
        }
        let index = (*page).capacity;
        if index == (*page).reserved {
            return 0 as *mut u8;
        }
        (*page).capacity = index + 1;
        (*page).used += 1;
        let start = (*page).start;
        operations::with_addr(start, operations::addr(start) + index * (*page).block_size)
    }
}

/// The block that has this address in it.
pub unsafe fn block_of(page: *mut Page, inside: *mut u8) -> *mut Block
    ghost p: { specs.Page }
    ghost i: { ℕ }
    ghost offset: { ℕ }
    requires* { specs.fact ((page ≡ specs.page_at p) × specs.IsInside p i offset inside) }
    requires* { specs.permit p i }
    ensures* { specs.fact (result ≡ specs.block_at p i) }
    ensures* { specs.permit p i }
{
    unsafe {
        let address = operations::addr(inside);
        let offset = (address - operations::addr((*page).start)) % (*page).block_size;
        operations::with_addr(inside, address - offset) as *mut Block
    }
}
