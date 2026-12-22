// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a pointer that owns a `dyn` needs from its table.
//!
//! Each `hidden` is the MIR type that the table was made for.

use crate::intrinsics;
use crate::object::{DynDrop, Table};
use crate::ptr::NonNull;

impl<T, D> Table<T, D> {
    /// From here on, only a proof knows `T`.
    #[inline]
    pub fn into_raw(self) -> NonNull<()>
        ensures* { specs.object.ftable T-name D-name self-model result-mir }
    {
        unsafe { intrinsics::retype(self) }
    }
}

#[inline]
pub unsafe fn size_of_hidden(table: NonNull<()>) -> usize
    ghost hidden: { specs.Concrete }
    requires* { specs.object.measures table-mir hidden }
    ensures* { specs.fact (result ≡ specs.type_size hidden) }
{
    unsafe { intrinsics::size_from(table) }
}

#[inline]
pub unsafe fn align_of_hidden(table: NonNull<()>) -> usize
    ghost hidden: { specs.Concrete }
    requires* { specs.object.measures table-mir hidden }
    ensures* { specs.fact (result ≡ specs.type_align hidden) }
{
    unsafe { intrinsics::align_from(table) }
}

/// `drop_in_place` for an object. A clause sees a `dyn` as its model, with the last value of each `&mut`.
#[inline]
pub unsafe fn drop_hidden<D: DynDrop>(target: NonNull<u8>, table: NonNull<()>)
    ghost hidden: { specs.Concrete }
    ghost model: { specs.Model }
    requires* { specs.object.hidden_at D-name hidden model target table-mir }
    ensures* { specs.object.room_for hidden target }
    ensures { D-Drop.dropped (this-call.ends, model) }
    total_if { (D-is_total ≡ true) × D-Drop.drop-total_if this-call (this-call.ends, model) }
    panics_only_if { D-Drop.drop-allows this-call (this-call.ends, model) panic }
{
    unsafe { intrinsics::drop_from(table, target) }
}
