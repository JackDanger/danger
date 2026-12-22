// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The object of a storage, and the pointer to it.

ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating.Storage use AddsStorage, MayAlign, Raises };
ghost { from Rattle.limits.specs.TheConstants use MAX_FIXED_VALUE_BYTES };

use crate::builder::Builder;
use crate::fold;
use crate::fold::arithmetic::alu;
use flat_ir::*;

/// With its padding, it stays under the limit on an object's size.
const MAX_PADDED: u32 = 1 << 24;

#[total]
pub fn may_align(size: u32, align: u64) -> bool
    ensures { result ≡ true → MayAlign size align }
{
    match align {
        1 | 2 | 4 | 8 | 16 | 32 => true,
        64 | 128 | 256 | 512 | 1024 | 2048 | 4096 => size <= MAX_PADDED,
        _ => false,
    }
}

/// The frame is aligned to 16. Storage that needs more than 64, and with `pads` 32 or 64, gets room
/// to start further in.
pub fn storage(b: &mut Builder, size: u32, align: u32, pads: bool) -> Value
    requires { IsIndexed b.old × MayAlign size align }
    ensures meaning { AddsStorage b.old b.new size align result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_padded(size, align, pads) {
        let start = b.object(size.max(1) + (align - 16), 16);
        raised(b, start, align)
    } else {
        b.object(size, align)
    }
}

fn is_padded(size: u32, align: u32, pads: bool) -> bool
    requires { MayAlign size align }
    ensures padded { result ≡ true → (32 ≤ align) × (align ≤ 4096) × (size ≤ MAX_FIXED_VALUE_BYTES) }
    ensures plain { result ≡ false → align ≤ 64 }
{
    align > 64 || pads && align >= 32 && size <= MAX_PADDED
}

/// Takes an address up to a multiple of a power of two.
fn raised(b: &mut Builder, start: Value, align: u32) -> Value
    requires { IsIndexed b.old × ValueExists b.old start × (1 ≤ align) }
    ensures meaning { Raises b.old b.new start align result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let zero = fold::constant(b, 0);
    let back = alu(b, SUB, 8, zero, start);
    let mask = fold::constant(b, align as u64 - 1);
    let pad = alu(b, AND, 8, back, mask);
    alu(b, ADD, 8, start, pad)
}
