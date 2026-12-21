// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Frees that follow each other in a small page that no heap has. They go to it together.

use crate::abandoned;
use crate::hints;
use crate::page::{self, Page};
use crate::segment;
use crate::size::SEGMENT_SHIFT;
use crate::stack::Block;
use core::operations;

const LONGEST: usize = 64;

pub struct Run {
    /// The page of the last free.
    pub page: *mut Page,

    pub count: usize,
    pub first: *mut Block,
    pub last: *mut Block,
}

/// Whether the block joined the run. If not, the run has ended, and the caller still has the block.
#[inline]
pub unsafe fn join(run: *mut Run, page: *mut Page, block: *mut Block, is_small: bool) -> bool
    ghost p: { specs.Page }
    ghost i: { ℕ }
    requires* { specs.fact ((page ≡ specs.page_at p) × (block ≡ specs.block_at p i)) }
    requires* { specs.known p }
    requires* { specs.whole_block p i }
    requires* { specs.run run }
    ensures* { specs.run run }
    ensures* { specs.unless_kept result p i }
{
    unsafe {
        let count = (*run).count;
        let follows = operations::addr(page) == operations::addr((*run).page);
        if !(follows & is_small) {
            return restart(run, page);
        }
        if page::owner(page) != page::NO_OWNER {
            return restart(run, page);
        }
        let out = page::out(page);
        if count == 0 {
            (*run).page = page;
            (*run).last = block;
        } else {
            (*block).next = (*run).first;
        }
        (*run).first = block;
        if (count + 1 == LONGEST) | (count + 1 == out) {
            (*run).count = 0;
            free_left(page, block, (*run).last, count + 1);
            return true;
        }
        (*run).count = count + 1;
        true
    }
}

/// The next free may start a run in this page. This is false.
#[inline]
unsafe fn restart(run: *mut Run, page: *mut Page) -> bool
    requires* { specs.run run }
    ensures { result ≡ false }
    ensures* { specs.run run }
{
    unsafe {
        let count = (*run).count;
        if count != 0 {
            free_left((*run).page, (*run).first, (*run).last, count);
        }
        (*run).count = 0;
        (*run).page = page;
        false
    }
}

#[inline]
pub unsafe fn end(run: *mut Run)
    requires* { specs.run run }
    ensures* { specs.run run }
{
    unsafe {
        let count = (*run).count;
        if count != 0 {
            (*run).count = 0;
            free_left((*run).page, (*run).first, (*run).last, count);
        }
    }
}

/// For a block of a page that has another owner, or none.
#[inline]
pub unsafe fn free_other(page: *mut Page, block: *mut Block, owner: usize)
    ghost p: { specs.Page }
    ghost i: { ℕ }
    requires* { specs.fact ((page ≡ specs.page_at p) × (block ≡ specs.block_at p i)) }
    requires* { specs.known p }
    requires* { specs.whole_block p i }
{
    unsafe {
        if owner == page::NO_OWNER {
            free_left(page, block, block, 1);
        } else if page::had_count(page::free_remote(page, block, block)) {
            abandoned::reclaim_known(operations::addr(segment::of(page as *mut u8)));
        }
    }
}

/// The blocks link from the first to the last.
unsafe fn free_left(page: *mut Page, first: *mut Block, last: *mut Block, count: usize)
    ghost p: { specs.Page }
    ghost more: { ℕ }
    requires { (count ≡ more + 1) × more < 64 }
    requires* { specs.fact (page ≡ specs.page_at p) }
    requires* { specs.known p }
    requires* { specs.chain p more first last }
{
    unsafe {
        let segment = segment::of(page as *mut u8);
        let kind = hints::room_in((*page).bin, (*segment).page_shift == SEGMENT_SHIFT, true);
        let reserved = (*page).reserved;
        let out = page::free_counted(page, first, last, count);
        if out == 0 {
            abandoned::reclaim_known(operations::addr(segment));
        } else if hints::is_worth_marking(out, reserved) {
            abandoned::note_room(operations::addr(segment), kind);
        }
    }
}
