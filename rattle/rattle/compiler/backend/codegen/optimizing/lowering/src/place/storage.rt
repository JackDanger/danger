// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Storage, and the fields of structs, enums and arrays.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Internal.Functions use answers_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost {
  from Rattle.to_mid.specs.Internal.Aggregates use
    Aligns, AreOutside, ConstructsFrom, ConstructsIn, FindsValues, IsLaidOut, IsWidened, slack_for
};
ghost { from Rattle.to_mid.specs.Internal.Control.Hiding use CanHide };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasValue, HasValues, IsAssignable, IsSet as IsSet_, Knows, Makes, Stays, greatest,
    largest_value, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Operands use Allocates, HasShape, HidesStorage };
ghost { from Rattle.to_mid.specs.Internal.Places use HasOffsets };
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized };
ghost { from Rattle.to_mid.specs.Internal.Slots use fixed, is_unread };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { from RattleLanguage.Options use is_some };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::builder::{Builder, Word, number};
use crate::function::Lowering;
use crate::place::address;
use crate::place::address::{field_offset, find_offset};
use crate::value::{Part, Source, Value, as_size};
use crate::{Declined, value};
use layout::{Layouts, ShapeId};
use limits::MAX_OFFSET;
use mid::BinOp;
use mir::{List, Local, Operand, Ty};

/// How many bytes the shadow of one byte of the stack has.
const SHADOW: u64 = 1 << 15;

pub(crate) fn laid_out(pass: &mut Lowering<'_>, ty: Ty) -> Option<ShapeId>
    requires { IsSet_ pass.old }
    ensures value { IsLaidOut pass.old pass.new ty result }
    ensures exists { Stays pass.old pass.new }
{
    let shape = pass.layouts.shape(ty);
    if shape.is_none() {
        pass.out.declined = Some(Declined::TooLarge);
    }
    shape
}

/// The storage lasts until the statement ends.
pub(crate) fn allocate_storage<level l>(pass: &mut Lowering<'_>, pointer: Local, ty: Ty)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc pointer) }
    ensures value { Allocates pass.old pass.new pointer (ty_of ty) }
    ensures exists { Stays pass.old pass.new }
{
    let Some(shape) = laid_out(pass, ty) else {
        return;
    };
    let layout = pass.layouts.layout(shape);
    if layout.size() > MAX_OFFSET as u64 || layout.align() > MAX_OFFSET as u64 {
        return pass.out.declined = Some(Declined::TooLarge);
    }

    let start = aligned_storage(&mut pass.out, layout.size(), layout.align());
    pass.set_word(pointer, start);
}

pub(crate) fn is_unread(pass: &Lowering<'_>, local: Local) -> bool
    requires { local < length pass.now.unread }
    ensures { result ≡ is_unread (fixed pass.now) local }
{
    pass.unread[local as usize]
}

pub(crate) fn can_hide(layouts: &Layouts<'_>, ty: Ty) -> bool
    ensures { IsTrue result → CanHide layouts.now (ty_of ty) }
{
    match layouts.shape(ty) {
        Some(shape) => divides_shadow(layouts.layout(shape).align()),
        None => false,
    }
}

pub(crate) fn hidden_size(layouts: &Layouts<'_>, ty: Ty) -> Option<u64>
    ensures {
        IfSome result λ size.
          (it : CanHide layouts.now (ty_of ty)) × (((answers_of layouts.now).layout it.shape).size
            ≡ size)
    }
{
    let layout = layouts.layout(layouts.shape(ty)?);
    if divides_shadow(layout.align()) {
        Some(layout.size())
    } else {
        None
    }
}

fn divides_shadow(align: u64) -> bool
    requires { 0 < align }
    ensures { IsTrue result → 2 ^ 15 % align ≡ 0 }
{
    SHADOW % align == 0
}

/// Nothing reads the pointer, so the storage lies in the shadow of a few bytes of the area.
pub(crate) fn hide_storage<level l>(pass: &mut Lowering<'_>, pointer: Local, ty: Ty)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc pointer) }
    ensures value { HidesStorage pass.old pass.new pointer (ty_of ty) }
    ensures exists { Stays pass.old pass.new }
{
    let Some(shape) = laid_out(pass, ty) else {
        return;
    };
    let layout = pass.layouts.layout(shape);
    pass.out.allocate(layout.size() / SHADOW + 1);
}

pub(crate) fn extract_any<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    operand: Operand,
    variant: u32,
    index: u32,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.assign local (Mir.extract (operand_of operand) variant index))
    }
    ensures exists { Stays pass.old pass.new }
{
    // No constant has a type with fields.
    let Operand::Copy(_) = operand else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    let shape = pass.shape_of(operand);
    let Some(offset) = find_offset(pass.layouts, shape, variant, index as u64) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    let whole = pass.value(operand);
    pass.set(local, whole.slice(as_size(offset), pass.home(local).size));
}

pub(crate) fn construct_any<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    shape: ShapeId,
    variant: u32,
    fields: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by fields)
        × AreSized pass.old fields
    }
    requires shaped { HasShape pass.old (Operand.Copy local) shape }
    requires parts { is_some ((answers_of pass.old.layouts.now).get shape) ≡ true }
    requires placed { HasOffsets pass.old.layouts.now shape variant (length fields) }
    ensures value {
        (ty : Mir.Ty)
        → LowersStatement pass.old pass.new
            (Mir.assign local (Mir.construct ty variant (map operand_of fields)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let values = values_of(pass, fields);
    construct_from(pass, local, shape, variant, &values);
}

pub(crate) fn values_of(pass: &mut Lowering<'_>, fields: List<'_, Operand>) -> Vec<Value>
    requires {
        IsSet_ pass.old × Knows pass.old (greatest named_by fields) × AreSized pass.old fields
    }
    ensures value { FindsValues pass.old pass.new fields result }
    ensures exists { Stays pass.old pass.new × HasValues pass.new.out result }
{
    let mut values = Vec::new();
    for field in fields {
        values.push(pass.value(field));
    }
    values
}

pub(crate) fn construct_from(
    pass: &mut Lowering<'_>,
    local: Local,
    shape: ShapeId,
    variant: u32,
    fields: &[Value],
)
    requires exist {
        IsSet_ pass.old × HasValues pass.old.out fields.now × Knows pass.old (suc local)
    }
    requires shaped { HasShape pass.old (Operand.Copy local) shape }
    requires parts { is_some ((answers_of pass.old.layouts.now).get shape) ≡ true }
    requires placed { HasOffsets pass.old.layouts.now shape variant (length fields.now) }
    ensures value { ConstructsFrom pass.old pass.new local variant fields.now }
    ensures exists { Stays pass.old pass.new }
{
    let home = pass.home(local);
    construct_in(pass, local, shape, variant, fields, home);
}

/// Builds the local's value in `home`, which needn't be its own.
pub(crate) fn construct_in(
    pass: &mut Lowering<'_>,
    local: Local,
    shape: ShapeId,
    variant: u32,
    fields: &[Value],
    home: Value,
)
    requires exist {
        IsSet_ pass.old × HasValues pass.old.out fields.now × Knows pass.old (suc local)
    }
    requires room { HasValue pass.old.out home × IsAssignable home }
    requires shaped { HasShape pass.old (Operand.Copy local) shape }
    requires parts { is_some ((answers_of pass.old.layouts.now).get shape) ≡ true }
    requires placed { HasOffsets pass.old.layouts.now shape variant (length fields.now) }
    ensures value { ConstructsIn (λ it. it ≡ home) pass.old pass.new local variant fields.now }
    ensures exists { Stays pass.old pass.new }
{
    let mut parts = Vec::new();
    for &value in fields {
        let offset = field_offset(pass.layouts, shape, variant, parts.len() as u64);
        parts.push((as_size(offset), value));
    }

    if let Some(bits) = pass.layouts.known_shape(shape).tag_of_variant(variant) {
        let tag = pass.layouts.known_shape(shape).tag();
        let (start, size) = (as_size(tag.offset()), as_size(tag.size()));
        let width = tag_width(&parts, start, size, home.size);
        parts.push((start, Value::new(Source::Bits(bits), width)));
    }
    value::assign_parts(&mut pass.out, home, &parts);
}

/// A tag fills its word if no field lies there, since a load of the word would wait for a
/// narrower store.
fn tag_width(fields: &[Part], start: u32, size: u32, whole: u32) -> u32
    ensures value { (result ≡ size) ⊎ IsWidened fields.now start size whole result }
    ensures inside { (result ≡ size) ⊎ (start + result ≤ whole) }
{
    let word = if start % 8 == 0 { 8 } else { 4 };
    let end = start as u64 + word as u64;
    if start % 4 != 0 || word <= size || end > whole as u64 || !are_outside(fields, start, word) {
        return size;
    }
    word
}

fn are_outside(parts: &[Part], start: u32, size: u32) -> bool
    ensures { IsTrue result → AreOutside parts.now start size }
{
    for &(offset, value) in parts {
        let is_before = offset as u64 + value.size as u64 <= start as u64;
        if !is_before && (offset as u64) < start as u64 + size as u64 {
            return false;
        }
    }
    true
}

fn slack_for(size: u64, align: u64) -> u64
    ensures { result ≡ slack_for size align }
{
    if align > 8 && (size < 16 || align > 16) {
        align - 1
    } else {
        0
    }
}

fn aligned_storage(out: &mut Builder, size: u64, align: u64) -> Word
    requires { (size ≤ largest_value) × (align ≤ largest_value) }
    ensures value { Aligns out.old out.new size align result }
    ensures exists { Makes out.old out.new result }
{
    let slack = slack_for(size, align);
    let room = out.allocate((size + slack).max(1));
    let start = address::pointer(out, room);
    if slack == 0 {
        return start;
    }

    let raised = out.whole(BinOp::Add, start, number(slack));
    out.whole(BinOp::And, raised, number(!slack))
}
