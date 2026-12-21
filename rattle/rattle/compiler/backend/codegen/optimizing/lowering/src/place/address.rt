// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes the address of a place.

ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent, answers_of };
ghost { from Rattle.machine.specs.Sizes use factor as Number_factor_ };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Base, Index };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, Has, HasAddress, HasAnyRoom, HasMovement, HasSoMany, IsAfter, Makes, MakesAddress,
    named_by_place, named_by_step, needed_by, needed_by_base, needed_by_movement
};
ghost { from Rattle.to_mid.specs.Internal.Locals use StaysInArea, at_base };
ghost {
  from Rattle.to_mid.specs.Internal.Moves use
    AddressesIn, Advanced, Advances, KeepsBase, can_displace
};
ghost {
  from Rattle.to_mid.specs.Internal.Places use
    Addresses, HasFields, HasLocated, HasOffsets, Projects, distance, is_access_size, is_based,
    offset_of, tag_size
};
ghost {
  from Rattle.to_mid.specs.Internal.Temporaries use
    Gives, GivesIn, address_at, address_in, count, is_earlier, is_earlier_address
};
ghost { use Rattle.to_mid.specs.Internal.Words };
ghost { from Rattle.to_mid.types use place-address-Movement as Movement };
ghost { use RattleLanguage.Options };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Words use displace as Number_past_ };
ghost { from std.Option use some };

use crate::Declined;
use crate::builder::{Builder, Word, number, word};
use crate::function::word_for;
use ids::Class;
use layout::{Layouts, Shape, ShapeId};
use machine::Scale;
use mid::{Addr, Base, BinOp, Index, Inst, Reg};
use mir::{Place, Projection};

/// How far a projection moves an address.
#[derive(Clone, Copy)]
pub enum Movement {
    Bytes(u64),
    /// A count and a stride.
    Steps(Word, u64),
}

/// Nothing, if it isn't a struct, an enum or an array.
pub fn parts_of<'a>(layouts: &'a Layouts<'_>, shape: ShapeId) -> Option<&'a Shape>
    requires { IsCurrent layouts.now shape }
    ensures {
        IfSome result λ own.
          HasFields layouts.now (Some shape) own.now × (is_access_size own.now.tag.size ≡ true)
    }
{
    let own = layouts.find_shape(shape)?;
    let holds = is_access_size(own.tag().size());
    prove! { holds ≡ true };
    Some(own)
}

#[total]
fn is_access_size(size: u64) -> bool
    ensures { result ≡ is_access_size size }
{
    size <= 2 || size == 4 || size == 8
}

pub fn find_offset(layouts: &Layouts<'_>, shape: ShapeId, variant: u32, index: u64) -> Option<u64>
    requires { IsCurrent layouts.now shape }
    ensures { IfSome result λ offset. offset_of layouts.now shape variant index ≡ some offset }
{
    parts_of(layouts, shape)?.offset(variant, index)
}

/// Whether the variant has room for this many.
pub fn has_fields(layouts: &Layouts<'_>, shape: ShapeId, variant: u32, count: usize) -> bool
    requires { IsCurrent layouts.now shape }
    ensures shaped { IsTrue result → is_some ((answers_of layouts.now).get shape) ≡ true }
    ensures placed { IsTrue result → HasOffsets layouts.now shape variant count }
    ensures tagged { IsTrue result → tag_size layouts.now shape ≤ 8 }
{
    match parts_of(layouts, shape) {
        Some(own) => count as u64 <= own.field_count(variant).unwrap_or(0),
        None => false,
    }
}

pub fn field_offset(layouts: &Layouts<'_>, shape: ShapeId, variant: u32, index: u64) -> u64
    requires { Options.is_some (offset_of layouts.now shape variant index) ≡ true }
    ensures { offset_of layouts.now shape variant index ≡ some result }
{
    let Some(offset) = layouts.known_shape(shape).offset(variant, index) else {
        unreachable!()
    };
    offset
}

/// An array's stride is where its second element starts. With fewer, it doesn't matter.
fn array_stride(layouts: &Layouts<'_>, array: ShapeId) -> Option<u64>
    requires { IsCurrent layouts.now array }
    ensures { IfSome result λ stride. stride ≡ Words.or_zero (offset_of layouts.now array 0 1) }
{
    match parts_of(layouts, array)?.offset(0, 1) {
        Some(offset) => Some(offset),
        None => Some(0),
    }
}

/// Also gives the type that it leads to, if the function names that.
fn project(
    layouts: &Layouts<'_>,
    ty: Option<ShapeId>,
    projection: Projection,
) -> Option<(Movement, Option<ShapeId>)>
    requires { IfSome ty (IsCurrent layouts.now) }
    ensures current { IfSome result λ step. IfSome step.1 (IsCurrent layouts.now) }
    ensures value { IfSome result λ step. Projects layouts.now ty projection step.0 step.1 }
    ensures exists { IfSome result λ step. needed_by_movement step.0 ≤ named_by_step projection }
{
    if let Projection::Unaligned = projection {
        return Some((Movement::Bytes(0), ty));
    }

    let shape = ty?;
    match projection {
        Projection::Field(variant, index) => Some((
            Movement::Bytes(find_offset(layouts, shape, variant, index as u64)?),
            layouts.field(shape, variant, index as u64),
        )),
        Projection::Element(index) => Some((
            Movement::Steps(word_for(index), array_stride(layouts, shape)?),
            layouts.element(shape),
        )),
        Projection::Further(count) => Some((
            Movement::Steps(word_for(count), layouts.layout(shape).size()),
            ty,
        )),
        Projection::Unaligned => unreachable!(),
    }
}

/// A place's address and type, if each projection applies. `root` is the type that its pointer
/// leads to.
pub(crate) fn locate(
    out: &mut Builder,
    layouts: &Layouts<'_>,
    root: ShapeId,
    place: Place<'_>,
) -> Option<(Addr, Option<ShapeId>)>
    requires { HasSoMany out.old (named_by_place place) × IsCurrent layouts.now root }
    ensures current { IfSome result λ found. IfSome found.1 (IsCurrent layouts.now) }
    ensures found {
        IfSome result
          λ found. HasLocated out.old out.new layouts.now root place found.0 found.1
    }
    ensures advances {
        (answers_of layouts.now).shape place.ty ≡ Some root → Advances out.old out.new
    }
    ensures exists { Grows out.old out.new × HasAnyRoom out.new result }
{
    let Place {
        pointer,
        mut projections,
        ..
    } = place;
    let mut address = at(out, word_for(pointer));
    let mut ty = Some(root);

    while let Some(projection) = projections.next() {
        let step = project(layouts, ty, projection)?;
        address = move_by(out, address, step.0);
        ty = step.1;
    }
    Some((address, ty))
}

fn move_by(out: &mut Builder, address: Addr, movement: Movement) -> Addr
    requires { HasAddress out.old address × HasMovement out.old movement }
    ensures value {
        is_based address ≡ true
        → Addresses out.old out.new result λ regs. address_in regs address + distance regs movement
    }
    ensures exists { MakesAddress out.old out.new result }
{
    match movement {
        Movement::Bytes(bytes) => advance(out, address, bytes),
        Movement::Steps(count, stride) => index(out, address, count, stride),
    }
}

pub(crate) fn at(out: &mut Builder, pointer: Word) -> Addr
    requires { Has out.old pointer }
    ensures value { Addresses out.old out.new result λ regs. operand regs pointer }
    ensures anywhere { AddressesIn out.old out.new result λ _ regs. operand regs pointer }
    ensures plain { result.index ≡ Index.None }
    ensures based { is_based result ≡ true }
    ensures exact { result.disp ≡ pos 0 }
    ensures lists { out.new.pieces ≡ out.old.pieces }
    ensures late { min (needed_by pointer) (count out.old + 1) ≤ needed_by_base result.base }
    ensures there { is_earlier_address (count out.new) result ≡ true }
    ensures exists { MakesAddress out.old out.new result }
{
    let reg = out.register(Class::Int, pointer);
    Addr {
        base: Base::Reg { reg },
        index: Index::None,
        disp: 0,
    }
}

pub(crate) fn of_register(reg: Reg) -> Addr
    ensures { result ≡ at_base (Base.Reg reg) 0 }
{
    Addr {
        base: Base::Reg { reg },
        index: Index::None,
        disp: 0,
    }
}

/// Declines, and gives an address to go on with.
pub(crate) fn nowhere(out: &mut Builder, reason: Declined) -> Addr
    ensures quits { Advances out.old out.new × (out.new.declined ≡ Some reason) }
    ensures based { is_based result ≡ true }
    ensures there { is_earlier_address (count out.new) result ≡ true }
    ensures exists { MakesAddress out.old out.new result }
{
    let address = at(out, number(0));
    out.declined = Some(reason);
    address
}

pub(crate) fn pointer(out: &mut Builder, addr: Addr) -> Word
    requires { HasAddress out.old addr }
    ensures based {
        is_based addr ≡ true → Gives out.old out.new result λ regs. address_in regs addr
    }
    ensures anywhere {
        GivesIn out.old out.new result (λ _ _. true) λ world regs. address_at world regs addr
    }
    ensures there { is_earlier (count out.new) result ≡ true }
    ensures lists { out.new.pieces ≡ out.old.pieces }
    ensures is_new { IsAfter out.old result }
    ensures exists { Makes out.old out.new result }
{
    let dst = out.next_register();
    word(out.define(Class::Int, Inst::Lea { dst, addr }))
}

pub(crate) fn advance(out: &mut Builder, address: Addr, bytes: u64) -> Addr
    requires { HasAddress out.old address }
    ensures based {
        is_based address ≡ true
        → Addresses out.old out.new result λ regs. address_in regs address + bytes
    }
    ensures anywhere { Advanced out.old out.new address bytes result }
    ensures near { StaysInArea address bytes result }
    ensures exists { MakesAddress out.old out.new result }
{
    if let Some(disp) = displaced(address.disp, bytes) {
        return Addr {
            base: address.base,
            index: address.index,
            disp,
        };
    }

    let start = pointer(out, address);
    let further = out.whole(BinOp::Add, start, number(bytes));
    at(out, further)
}

pub(crate) fn index(out: &mut Builder, address: Addr, count: Word, stride: u64) -> Addr
    requires { HasAddress out.old address × Has out.old count }
    ensures based {
        is_based address ≡ true
        → Addresses out.old out.new result
            λ regs. address_in regs address + distance regs (Movement.Steps count stride)
    }
    ensures anywhere {
        AddressesIn out.old out.new result
          λ world regs. address_at world regs address + operand regs count * stride
    }
    ensures kind { KeepsBase address result }
    ensures exists { MakesAddress out.old out.new result }
{
    if let Some(scale) = scale_for(stride) {
        return scaled(out, address, count, scale);
    }

    let bytes = out.whole(BinOp::Mul, count, number(stride));
    scaled(out, address, bytes, Scale::X1)
}

fn scaled(out: &mut Builder, address: Addr, count: Word, scale: Scale) -> Addr
    requires { HasAddress out.old address × Has out.old count }
    ensures based {
        is_based address ≡ true
        → Addresses out.old out.new result
            λ regs. address_in regs address + operand regs count * Number_factor_ scale
    }
    ensures anywhere {
        AddressesIn out.old out.new result
          λ world regs. address_at world regs address + operand regs count * Number_factor_ scale
    }
    ensures kind { KeepsBase address result }
    ensures exists { MakesAddress out.old out.new result }
{
    let start = without_index(out, address);
    let reg = out.register(Class::Int, count);
    Addr {
        base: start.base,
        index: Index::Scaled { reg, scale },
        disp: start.disp,
    }
}

fn without_index(out: &mut Builder, address: Addr) -> Addr
    requires { HasAddress out.old address }
    ensures value {
        is_based address ≡ true → Addresses out.old out.new result λ regs. address_in regs address
    }
    ensures anywhere {
        AddressesIn out.old out.new result λ world regs. address_at world regs address
    }
    ensures kind { KeepsBase address result }
    ensures plain { result.index ≡ Index.None }
    ensures exists { MakesAddress out.old out.new result }
{
    if let Index::None = address.index {
        return address;
    }
    let pointer = pointer(out, address);
    at(out, pointer)
}

fn displaced(disp: i32, bytes: u64) -> Option<i32>
    ensures value { IfSome result λ sum. Number_past_ 0 sum ≡ Number_past_ bytes disp }
    ensures fits { is_some result ≡ can_displace disp bytes }
{
    if disp < 0 || bytes > (i32::MAX - disp) as u64 {
        return None;
    }
    Some(disp + bytes as i32)
}

fn scale_for(stride: u64) -> Option<Scale>
    ensures { IfSome result λ scale. Number_factor_ scale ≡ stride }
{
    match stride {
        1 => Some(Scale::X1),
        2 => Some(Scale::X2),
        4 => Some(Scale::X4),
        8 => Some(Scale::X8),
        _ => None,
    }
}
