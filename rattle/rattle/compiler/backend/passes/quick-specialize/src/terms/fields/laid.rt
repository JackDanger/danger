// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps the layouts and the offsets that have been found.

ghost { from Rattle.specializer.specs.Internal.Terms.Handles use KeepsFound };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

use crate::table::Table;
use crate::terms::TermId;
use layout::ShapeId;

#[derive(Clone, Copy)]
pub struct Laid {
    pub ty: TermId,
    pub id: ShapeId,
}

#[derive(Clone, Copy)]
pub struct Placed {
    pub ty: TermId,
    pub variant: u32,
    pub index: u32,
    pub offset: u64,
}

#[derive(Drop)]
pub struct Found {
    /// By the number of the type's shape.
    pub shapes: Table<Option<Laid>>,
    /// By `slot`. A field takes the place of another.
    pub fields: Table<Option<Placed>>,
}

impl Found {
    #[never_panics]
    pub fn new() -> Found
        ensures { (result.shapes ≡ []) × (result.fields ≡ []) }
    {
        Found {
            shapes: Table::new(),
            fields: Table::new(),
        }
    }
}

#[inline(always)]
#[never_panics]
pub(super) fn find(all: &Table<Option<Laid>>, number: u32, ty: TermId) -> Option<ShapeId>
    ensures {
        IfSome result λ id. get_elem__ all.now number ≡ some (Some (record { ty = ty; id = id }))
    }
{
    if number >= all.len() {
        return None;
    }
    match all.lend(number) {
        Some(it) if it.ty == ty => Some(it.id),
        _ => None,
    }
}

/// One of 4096.
#[inline(always)]
#[never_panics]
pub(super) fn slot(ty: TermId, variant: u32, index: u32) -> u32
    ensures { result < 4096 }
{
    let key = ty ^ variant.rotate_left(20) ^ index.rotate_left(26);
    key.wrapping_mul(0x9E37_79B9) >> 20
}

#[inline(always)]
#[never_panics]
pub(super) fn find_offset(
    all: &Table<Option<Placed>>,
    slot: u32,
    ty: TermId,
    variant: u32,
    index: u32,
) -> Option<u64>
    ensures {
        IfSome result λ offset.
          get_elem__ all.now slot
          ≡ some (Some (record { ty = ty; variant = variant; index = index; offset = offset }))
    }
{
    if slot >= all.len() {
        return None;
    }
    match all.lend(slot) {
        Some(it) if it.ty == ty && it.variant == variant && it.index == index => Some(it.offset),
        _ => None,
    }
}

#[never_panics]
pub(super) fn keep<T: Copy>(all: &mut Table<Option<T>>, number: u32, it: T)
    requires { number + 1 < 2 ^ 32 }
    ensures { KeepsFound all.old all.new it }
{
    all.grow(number + 1, None);
    all.put(number, Some(it));
}
