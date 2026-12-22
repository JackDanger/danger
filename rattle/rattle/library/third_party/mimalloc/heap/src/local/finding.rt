// ----------------------------------------------------------------------------
// Copyright (c) 2018, Microsoft Research, Daan Leijen
// This is free software; you can redistribute it and/or modify it under the
// terms of the MIT license. A copy of the license can be found in the file
// "LICENSE" at the root of this distribution.
// -----------------------------------------------------------------------------
// Modified by Anthropic, 2026-12-14

//! Looking for a free block in the pages that there are.

use super::{Local, enter, free_delayed, free_page, move_to_full, sweep_if_due};
use crate::abandoned;
use crate::hints;
use crate::lent;
use crate::page::{self, Page};
use crate::queue::{self, Link};
use crate::segment;
use crate::size::{self, MAX_PAGES, MAX_SMALL, MEDIUM_PAGES};
use crate::stack::Block;
use core::operations;

/// This is null if the bin needs a new page.
#[inline(always)]
pub unsafe fn reuse(local: *mut Local, bin: usize, is_first: bool) -> *mut Block
    ghost h: { specs.Local }
    ghost size: { ℕ }
    requires { specs.IsBinFor size bin }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.state h specs.running }
    ensures* { specs.state h specs.running }
    ensures* { specs.maybe_block result size }
{
    unsafe {
        free_delayed(local);
        let block = search(local, bin);
        if operations::addr(block) != 0 {
            return block;
        }
        if hints::is_any_filled() {
            let block = search_left(local, bin, is_first);
            if operations::addr(block) != 0 {
                return block;
            }
        }
        sweep_if_due(local);
        0 as *mut Block
    }
}

/// In what ended heaps have left: a page with room in the bin, or else an empty one.
#[inline(never)]
unsafe fn search_left(local: *mut Local, bin: usize, is_first: bool) -> *mut Block
    ghost h: { specs.Local }
    ghost size: { ℕ }
    requires { specs.IsBinFor size bin }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.state h specs.running }
    ensures* { specs.state h specs.running }
    ensures* { specs.maybe_block result size }
{
    unsafe {
        let page = lend_room(bin, is_first, (*local).id);
        if operations::addr(page) != 0 {
            enter(local, page, bin, false);
            sweep_if_due(local);
            let block = search(local, bin);
            if operations::addr(block) != 0 {
                return block;
            }
        }
        if size::block_size(bin) <= MAX_SMALL {
            start_small(local, bin)
        } else {
            start_larger(local, bin, is_first)
        }
    }
}

/// A page that others are draining comes last, so that blocks that stay gather in few pages.
fn lend_room(bin: usize, is_first: bool, start: usize) -> *mut Page
    requires { bin < specs.full }
    ensures* { specs.slots.maybe_lent result bin }
{
    let page = lend_in_either(bin, is_first, false, start);
    if unsafe { operations::addr(page) } != 0 {
        return page;
    }
    if size::block_size(bin) <= MAX_SMALL {
        return page;
    }
    lend_in_either(bin, is_first, true, start)
}

/// A bin's first page isn't a whole segment.
fn lend_in_either(bin: usize, is_first: bool, was_full: bool, start: usize) -> *mut Page
    requires { bin < specs.full }
    ensures* { specs.slots.maybe_lent result bin }
{
    let page = abandoned::lend_room(hints::room_in(bin, false, was_full), bin, start);
    if unsafe { operations::addr(page) } != 0 {
        return page;
    }
    if is_first | (size::block_size(bin) <= MAX_SMALL) {
        return page;
    }
    abandoned::lend_room(hints::room_in(bin, true, was_full), bin, start)
}

unsafe fn start_small(local: *mut Local, bin: usize) -> *mut Block
    ghost h: { specs.Local }
    ghost size: { ℕ }
    requires { specs.IsBinFor size bin × specs.bin_size bin ≤ 8192 }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.state h specs.running }
    ensures* { specs.state h specs.running }
    ensures* { specs.maybe_block result size }
{
    unsafe {
        let id = (*local).id;
        let lent = &raw mut (*local).lent;
        let kept = lent::take(lent);
        if operations::addr(kept) != 0 {
            return start(local, kept, bin, true);
        }
        if lent::has_unfilled(lent, MAX_PAGES) {
            return 0 as *mut Block;
        }
        let page = lent::borrow(lent, id);
        if operations::addr(page) == 0 {
            return 0 as *mut Block;
        }
        start(local, page, bin, true)
    }
}

unsafe fn start_larger(local: *mut Local, bin: usize, is_first: bool) -> *mut Block
    ghost h: { specs.Local }
    ghost size: { ℕ }
    requires { specs.IsBinFor size bin × 8192 < specs.bin_size bin }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.state h specs.running }
    ensures* { specs.state h specs.running }
    ensures* { specs.maybe_block result size }
{
    unsafe {
        let id = (*local).id;
        let lent = &raw mut (*local).lent;
        let kept = lent::take_medium(lent);
        if operations::addr(kept) != 0 {
            // Only a bin's first page may stay full until it is empty.
            return start(local, kept, bin, is_first);
        }
        if !is_first {
            abandoned::reclaim_some();
            return 0 as *mut Block;
        }
        if lent::has_unfilled(lent, MEDIUM_PAGES) {
            return 0 as *mut Block;
        }
        let page = lent::borrow_medium(lent, id);
        if operations::addr(page) != 0 {
            return start(local, page, bin, true);
        }
        0 as *mut Block
    }
}

unsafe fn start(local: *mut Local, page: *mut Page, bin: usize, was_free: bool) -> *mut Block
    ghost h: { specs.Local }
    ghost size: { ℕ }
    ghost s: { specs.Segment }
    ghost j: { ℕ }
    requires { specs.IsBinFor size bin × j < s.page_count × specs.slots.Suits s bin }
    requires* { specs.fact ((local ≡ specs.local_at h) × (page ≡ specs.page_header s j)) }
    requires* { specs.state h specs.running }
    requires* { specs.unlinked (specs.page_header s j) }
    requires* { specs.backs s }
    requires* { specs.blank s j }
    ensures* { specs.state h specs.running }
    ensures* { specs.maybe_block result size }
{
    unsafe {
        sweep_if_due(local);
        segment::start_page(page, size::block_size(bin), bin);
        enter(local, page, bin, was_free);
        page::extend(page);
        page::pop(page)
    }
}

/// This looks at each page of the bin once, and is null if none had a free block.
pub unsafe fn search(local: *mut Local, bin: usize) -> *mut Block
    ghost h: { specs.Local }
    ghost size: { ℕ }
    requires { specs.IsBinFor size bin }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.state h specs.running }
    ensures* { specs.state h specs.running }
    ensures* { specs.maybe_block result size }
{
    unsafe {
        let mut link = (*local).pages[bin];
        while operations::addr(link) != 0 {
            let page = link as *mut Page;
            link = (*link).next;
            page::collect(page);
            if (*page).used == 0 && !queue::is_alone(page as *mut Link) {
                free_page(local, page);
                continue;
            }
            page::extend(page);
            let block = page::pop(page);
            if operations::addr(block) != 0 {
                return block;
            }
            move_to_full(local, page);
        }
        0 as *mut Block
    }
}
