// ----------------------------------------------------------------------------
// Copyright (c) 2018, Microsoft Research, Daan Leijen
// This is free software; you can redistribute it and/or modify it under the
// terms of the MIT license. A copy of the license can be found in the file
// "LICENSE" at the root of this distribution.
// -----------------------------------------------------------------------------
// Modified by Anthropic, 2026-12-14

//! A segment is the aligned part of one mapping: a header, and then 32 small pages, 4 medium ones or a large one.

pub mod lending;

use crate::page::{self, NO_OWNER, Page};
use crate::queue::Link;
use crate::size::{HEADER, MAX_PAGES, SEGMENT, SEGMENT_SHIFT, TAIL};
use crate::stack::Block;
use crate::vacant;
use core::operations;

#[repr(C)]
pub struct Segment {
    pub link: Link,

    /// Its place on one of the stacks of abandoned segments.
    pub abandoned: Block,

    pub page_shift: usize,
    pub page_size: usize,
    pub page_count: usize,
    pub used: usize,
    pub mapping: *mut u8,
    pub owner: usize,

    /// With this, each page's header starts a cache line.
    pub padding: [usize; 7],

    pub pages: [Page; MAX_PAGES],

    /// The size of the mapping.
    pub mapped: usize,

    /// Until it has pages, whether all past the header is still the host's zeros.
    pub is_new: bool,
}

/// If the host has to be asked, it is for `wanted` bytes.
#[inline(never)]
pub fn map(page_shift: usize, page_size: usize, page_count: usize, wanted: usize) -> *mut Segment
    requires { specs.IsShape page_shift page_size page_count × specs.FitsSegment wanted }
    requires* { specs.fact specs.HasLink }
    ensures* { specs.unless_failed result (specs.new_segment result page_size page_count) }
{
    unsafe {
        // A segment of larger blocks may use little of its memory, which one that was kept has all in use.
        let segment = if page_count == MAX_PAGES { vacant::take(wanted) } else { vacant::take_from_host(wanted) };
        if operations::addr(segment) == 0 {
            return segment;
        }

        (*segment).page_shift = page_shift;
        (*segment).page_size = page_size;
        (*segment).page_count = page_count;
        (*segment).used = 0;
        (*segment).owner = NO_OWNER;

        let is_new = (*segment).is_new;
        let mut index = 0;
        while index < page_count {
            (*segment).pages[index].back = 0;
            (*segment).pages[index].in_use = false;
            (*segment).pages[index].is_held = false;
            (*segment).pages[index].is_new = is_new;
            let offset = if index == 0 { HEADER } else { index * page_size };
            (*segment).pages[index].start =
                operations::with_addr(segment, operations::addr(segment) + offset) as *mut u8;
            index += 1;
        }
        segment
    }
}

#[inline(never)]
pub unsafe fn unmap(segment: *mut Segment)
    ghost e: { specs.Entry }
    requires { specs.used_pages e ≡ 0 }
    requires* { specs.fact (segment ≡ specs.header_of e.segment) }
    requires* { specs.loose e }
    ensures* { specs.unmapped e.segment }
{
    unsafe {
        let page_count = (*segment).page_count;
        (*segment).is_new = false;
        if page_count == MAX_PAGES {
            vacant::keep(segment);
        } else {
            vacant::give_up(segment);
        }
    }
}

/// The segment that has this address in it.
#[inline]
pub fn of(inside: *mut u8) -> *mut Segment
    ensures* { specs.fact (result ≡ specs.at_address inside (inside.address - inside.address % specs.segment_size)) }
{
    unsafe { operations::with_addr(inside, operations::addr(inside) & !(SEGMENT - 1)) as *mut Segment }
}

#[inline]
pub unsafe fn page_of(segment: *mut Segment, inside: *mut u8) -> *mut Page
    ghost p: { specs.Page }
    ghost i: { ℕ }
    ghost offset: { ℕ }
    requires* { specs.fact ((segment ≡ specs.header_of p.segment) × specs.IsInside p i offset inside) }
    requires* { specs.permit p i }
    ensures* { specs.fact (result ≡ specs.page_at p) }
    ensures* { specs.permit p i }
{
    unsafe { &raw mut (*segment).pages[(operations::addr(inside) - operations::addr(segment)) >> (*segment).page_shift] }
}

#[inline]
pub unsafe fn owner(segment: *mut Segment) -> usize
    ghost s: { specs.Segment }
    ghost n: { ℕ }
    requires* { specs.fact (segment ≡ specs.header_of s) }
    requires* { specs.backs s }
    requires* { specs.segment_share s n }
    ensures* { specs.may_own s result }
    ensures* { specs.segment_share s n }
{
    unsafe { operations::atomic_load(&raw const (*segment).owner) }
}

pub unsafe fn set_owner(segment: *mut Segment, owner: usize)
    ghost e: { specs.Entry }
    requires* { specs.fact (segment ≡ specs.header_of e.segment) }
    requires* { specs.segment e }
    requires* { specs.may_own e.segment owner }
    ensures* { specs.segment e }
{
    unsafe { operations::atomic_store(&raw mut (*segment).owner, owner) }
}

pub unsafe fn is_filled(segment: *mut Segment) -> bool
    ghost e: { specs.Entry }
    requires* { specs.fact (segment ≡ specs.header_of e.segment) }
    requires* { specs.segment e }
    ensures { (result ≡ true) ↔ (specs.used_pages e ≡ e.segment.page_count) }
    ensures* { specs.segment e }
{
    unsafe { (*segment).used == (*segment).page_count }
}

/// The caller now holds it.
pub unsafe fn take_blank(segment: *mut Segment) -> *mut Page
    ghost e: { specs.Entry }
    requires { specs.used_pages e < e.segment.page_count }
    requires* { specs.fact (segment ≡ specs.header_of e.segment) }
    requires* { specs.segment e }
    ensures* { specs.page_taken e result }
{
    unsafe {
        let mut index = 0;
        while (*segment).pages[index].in_use {
            index += 1;
        }
        let page = &raw mut (*segment).pages[index];
        (*page).in_use = true;
        (*page).is_held = true;
        (*segment).used += 1;
        page
    }
}

pub unsafe fn start_page(page: *mut Page, block_size: usize, bin: usize)
    ghost s: { specs.Segment }
    ghost j: { ℕ }
    requires { j < s.page_count × specs.CanHold s block_size × specs.Holds bin block_size }
    requires* { specs.fact (specs.IsSegment s × (page ≡ specs.page_header s j)) }
    requires* { specs.blank s j }
    ensures* { specs.started s j bin }
{
    unsafe {
        let segment = of(page as *mut u8);
        let shift = (*segment).page_shift;
        let page_size = SEGMENT >> (SEGMENT_SHIFT - shift);
        let offset = operations::addr((*page).start) - operations::addr(segment);
        let next = ((offset >> shift) + 1) * page_size;
        page::init(page, next - next / SEGMENT * TAIL - offset, block_size, bin);
    }
}

pub unsafe fn return_page(segment: *mut Segment, page: *mut Page)
    ghost e: { specs.Entry }
    ghost j: { ℕ }
    requires { j < e.segment.page_count }
    requires* { specs.fact ((segment ≡ specs.header_of e.segment) × (page ≡ specs.page_header e.segment j)) }
    requires* { specs.segment e }
    requires* { specs.unlinked (specs.page_header e.segment j) }
    requires* { specs.blank e.segment j }
    ensures { 0 < specs.used_pages e }
    ensures* { specs.segment (specs.with_status e j specs.unused) }
{
    unsafe {
        (*page).in_use = false;
        (*page).is_held = false;
        (*segment).used -= 1;
    }
}
