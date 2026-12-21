// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the objects go in the frame.

ghost {
  from Rattle.flat.specs.Internal.Writing.Objects use
    AreLaid, AreNarrow, AreStacked, AreTidy, IsArea, IsEnough, LeavesNone
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::allocate::Allocator;
use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;
use limits::MAX_OFFSET;

/// Objects whose scopes don't overlap share their bytes. There are three areas: for the objects in
/// the function's scopes, for those under `SHARED`, and for the lasting ones.
#[total]
pub fn place(a: &mut Allocator, b: &Builder, calls: bool) -> bool
    requires objects { (length a.old.offsets ≡ length b.now.objects) × AreTidy b.now.objects }
    requires room { a.old.frame_size < 2 ^ 31 }
    ensures { IsTrue result → AreLaid b.now.objects calls a.old a.new }
{
    if !are_narrow(&a.offsets, &b.objects) {
        a.needs_padding = true;
        return false;
    }
    let least = least_area(&a.offsets, &b.objects, calls);
    let first = if least > 0 {
        round_up(a.frame_size, 16)
    } else {
        a.frame_size
    };
    if least.saturating_add(first as u64) > MAX_OFFSET as u64 {
        return false;
    }
    a.first = first;
    a.frame_size = first + low(least);
    let Some(left) = nest(a, &b.objects, first, false) else {
        return false;
    };
    if left {
        let Some(_) = nest(a, &b.objects, a.frame_size, true) else {
            return false;
        };
    }

    let end = stack(&mut a.offsets, &b.objects, round_up(a.frame_size, 8) as u64);
    a.frame_size = low(end);
    end <= MAX_OFFSET as u64
}

/// Whether the frame, which is aligned to 16, will do for each object that needs a place.
#[total]
fn are_narrow(offsets: &Table<u32>, objects: &Table<Room>) -> bool
    requires { length offsets.now ≡ length objects.now }
    ensures { IsTrue result → AreNarrow objects.now offsets.now (length objects.now) }
{
    for index in 0..objects.len() {
        if objects.item(index).align > 16 && offsets.item(index) != NONE {
            return false;
        }
    }
    true
}

/// The objects that have no place take addresses in the shadow of the others' area, which has
/// 2^15 for each of its bytes.
#[total]
fn least_area(offsets: &Table<u32>, objects: &Table<Room>, calls: bool) -> u64
    requires { (length offsets.now ≡ length objects.now) × AreTidy objects.now }
    ensures { IsEnough objects.now offsets.now calls result }
{
    let (mut hidden, mut least) = (0u64, 0u64);
    for index in 0..objects.len() {
        if offsets.item(index) == NONE {
            hidden += objects.item(index).size as u64 + 4096;
        } else {
            least = 1;
        }
    }
    least.max(hidden.div_ceil(1 << 15).saturating_sub(!calls as u64))
}

/// Puts each object of one area after the one whose scope it is in. The area starts at `first`,
/// and `aside` says that it is the one for what is under `SHARED`. Returns whether an object is
/// left for the other area, if the frame is small enough.
#[total]
fn nest(a: &mut Allocator, objects: &Table<Room>, first: u32, aside: bool) -> Option<bool>
    requires objects { (length a.old.offsets ≡ length objects.now) × AreTidy objects.now }
    requires room { (first ≤ a.old.frame_size) × (a.old.frame_size < 2 ^ 31) }
    ensures count { length a.new.offsets ≡ length a.old.offsets }
    ensures rest {
        a.new ≡ record a.old {
          frame_size = a.new.frame_size;
          offsets = a.new.offsets;
          waiting = a.new.waiting;
        }
    }
    ensures nests {
        IfSome result λ left.
          IsArea objects.now a.old.offsets aside first a.old.frame_size a.new.frame_size
            a.new.offsets
          × (left ≡ false → LeavesNone objects.now a.old.offsets aside (length objects.now))
    }
{
    let mut left = false;
    a.waiting.clear();
    for index in 0..objects.len() {
        let room = objects.item(index);
        // `NONE` is for the other area.
        let mut end = if room.outer < SHARED {
            low(a.waiting.item(room.outer))
        } else if (room.outer == SHARED) == aside {
            first
        } else {
            NONE
        };
        if a.offsets.item(index) != NONE && room.outer != LASTING {
            if end == NONE {
                left = true;
            } else {
                let offset = round_up(end, room.align);
                end = offset + room.size.max(1);
                if end > MAX_OFFSET {
                    return None;
                }
                a.offsets.put(index, offset);
                a.frame_size = a.frame_size.max(end);
            }
        }
        a.waiting.push(end as u64);
    }
    Some(left)
}

/// Puts the lasting objects one after another, and returns where the last ends.
#[total]
fn stack(offsets: &mut Table<u32>, objects: &Table<Room>, from: u64) -> u64
    requires objects { (length offsets.old ≡ length objects.now) × AreTidy objects.now }
    requires start { (from < 2 ^ 32) × (from % 8 ≡ 0) }
    ensures {
        result < 2 ^ 32
        → AreStacked objects.now offsets.old from result offsets.new (length objects.now)
    }
{
    let mut end = from;
    for index in 0..objects.len() {
        let room = objects.item(index);
        if offsets.item(index) != NONE && room.outer == LASTING {
            offsets.put(index, low(end));
            end += room.size.max(8) as u64;
        }
    }
    end
}

#[inline(always)]
#[total]
fn round_up(offset: u32, align: u32) -> u32
    requires { (0 < align) × (64 % align ≡ 0) × (offset + 64 < 2 ^ 32) }
    ensures { (offset ≤ result) × (result < offset + align) × (result % align ≡ 0) }
{
    (offset + align - 1) & !(align - 1)
}
