// ----------------------------------------------------------------------------
// Copyright (c) 2018-2024, Microsoft Research, Daan Leijen
// This is free software; you can redistribute it and/or modify it under the
// terms of the MIT license. A copy of the license can be found in the file
// "LICENSE" at the root of this distribution.
// -----------------------------------------------------------------------------
//
// ----------------------------------------------------------------------------
// Copyright (c) 2018, Microsoft Research, Daan Leijen
// This is free software; you can redistribute it and/or modify it under the
// terms of the MIT license. A copy of the license can be found in the file
// "LICENSE" at the root of this distribution.
// -----------------------------------------------------------------------------
// Modified by Anthropic, 2026-12-14

//! What a heap does when its thread ends.

use super::{Local, free_delayed, free_page, free_recent, move_from_full};
use crate::abandoned;
use crate::lent;
use crate::mapping;
use crate::page::{self, Page};
use crate::queue::{self, Link};
use crate::segment::{self, Segment};
use crate::shared;
use crate::size::FULL;
use core::operations;

pub unsafe fn end(local: *mut Local)
    ghost h: { specs.Local }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.ready h }
{
    unsafe {
        free_recent(local);
        while operations::addr((*local).pages[FULL]) != 0 {
            move_from_full(local, (*local).pages[FULL] as *mut Page);
        }
        free_delayed(local);

        let mut bin = 0;
        while bin < FULL {
            empty_bin(local, bin);
            bin += 1;
        }
        lent::hand_back(&raw mut (*local).lent, !0);
        abandon(&raw mut (*local).unfilled);
        abandon(&raw mut (*local).filled);
        mapping::unmap(
            shared::spare_heap(),
            local as *mut u8,
            operations::size_of::<Local>(),
        );
    }
}

unsafe fn empty_bin(local: *mut Local, bin: usize)
    ghost h: { specs.Local }
    requires { bin < specs.full }
    requires* { specs.fact (local ≡ specs.local_at h) }
    requires* { specs.state h (specs.emptying bin) }
    ensures* { specs.state h (specs.emptying (bin + 1)) }
{
    unsafe {
        let id = (*local).id;
        while operations::addr((*local).pages[bin]) != 0 {
            let page = (*local).pages[bin] as *mut Page;
            page::collect(page);
            if (*page).used == 0 {
                free_page(local, page);
            } else {
                queue::remove(&raw mut (*local).pages[bin], page as *mut Link);
                let was_lent = segment::owner(segment::of(page as *mut u8)) != id;
                abandoned::give_up(page, was_lent);
            }
        }
    }
}

unsafe fn abandon(first: *mut *mut Link)
    ghost members: { List specs.Entry }
    requires* { specs.segments first members }
    ensures* { specs.segments first [] }
{
    unsafe {
        while operations::addr(*first) != 0 {
            let segment = *first as *mut Segment;
            queue::remove(first, segment as *mut Link);
            abandoned::leave(segment);
        }
    }
}
