// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values that a local is assigned.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Locals use GoesOn, GoesOnTo, HoldsExisting, IsLaidOut };
ghost {
  from Rattle.flat.specs.Internal.Mir use
    ComputesValue, ReadsAccessed, ReadsAmong, ReadsOperand, ReadsValue
};
ghost { from Rattle.flat.specs.Internal.Operating.Halves use signs_of };
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use two_words };
ghost { from Rattle.flat.specs.Internal.Types use IsCompound, IsType };
ghost { from Rattle.layout.specs.Internal.Functions use answers_of };
ghost { from Rattle.mir.specs.Meaning use intrinsic_of, operand_of, place_of, rvalue_of, ty_of };
ghost { from Rattle.mir.types use operator-Intrinsic as Intrinsic_variants_ };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

use crate::calls::lookups;
use crate::data::doubles::NO_DOUBLES;
use crate::data::memory::in_memory;
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, EMPTY, FLAG, Form, Type, WORD, halves, names_scalar, parts};
use crate::fold::address;
use crate::from_mir::vectors::give;
use crate::from_mir::{Reader, callees, places};
use crate::scalars::long::Signs;
use crate::scalars::{intrinsics, long, wide};
use crate::{fold, scalars};
use flat_ir::*;
use layout::Layouts;
use mir::{
    Element, GenericArg, Intrinsic, List, Local, Operand, Place, Rvalue, TermIndex, Ty, WideOp,
};
use object::Symbol;

const VARIANT: Type = Type {
    form: Form::Unsigned,
    size: 4,
};

/// The result has the type that the operation gives, which `set` compares with the local's.
pub fn rvalue<level l>(r: &mut Reader<'_, '_>, local: Local, rvalue: Rvalue<'_>) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ComputesValue r.old r.new local (Mir.assign local (rvalue_of rvalue)) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = r.home(local).ty;
    match rvalue {
        Rvalue::Operand(operand) => r.operand(operand),
        Rvalue::ChooseBits(_, operand) => r.operand(operand),
        Rvalue::Binary(operator, own, left, right) => {
            let (left, right) = (r.operand(left), r.operand(right));
            if !r.l.is_supported {
                WORD.at(ANY)
            } else if left.ty.is_scalar() {
                scalars::binary(&mut r.l, operator, left, right)
            } else {
                long::binary(&mut r.l, operator, long::sign_of(own), left, right)
            }
        }
        Rvalue::Unary(operator, _, operand) => {
            if ty == TWO_WORDS {
                let whole = r.operand(operand);
                return long::unary(&mut r.l, operator, whole);
            }
            let value = r.scalar(operand);
            scalars::unary(&mut r.l, operator, value.ty, value.at)
        }
        Rvalue::MulAdd(_, _, left, right, addend) => {
            give(r, left);
            give(r, right);
            give(r, addend);
            intrinsics::mul_add_arguments(&mut r.l, ty)
        }
        Rvalue::Cast(from, to, operand) => {
            if has_long_side(from, ty) {
                let whole = r.operand(operand);
                return long::cast(&mut r.l, signs(from, to), whole, ty);
            }
            let value = r.scalar(operand);
            let value = scalars::convert(&mut r.l, value.ty, ty, value.at);
            r.l.scalar(ty.at(value))
        }
        Rvalue::RoundingCast(_, from, to, operand) => {
            if has_long_side(from, ty) {
                let whole = r.operand(operand);
                return long::floats::cast(&mut r.l, signs(from, to), whole, ty);
            }
            let value = r.scalar(operand);
            let value = scalars::convert(&mut r.l, value.ty, ty, value.at);
            r.l.scalar(ty.at(value))
        }
        Rvalue::TruncatingCast(from, to, operand) => {
            if has_long_side(from, ty) {
                let whole = r.operand(operand);
                return long::cast(&mut r.l, signs(from, to), whole, ty);
            }
            let value = r.scalar(operand);
            let value = scalars::truncate(&mut r.l, value.ty, ty, value.at);
            r.l.scalar(ty.at(value))
        }
        Rvalue::SaturatingCast(from, to, operand) => {
            if has_long_side(from, ty) {
                let whole = r.operand(operand);
                return long::floats::cast(&mut r.l, signs(from, to), whole, ty);
            }
            let value = r.scalar(operand);
            let value = scalars::saturate(&mut r.l, value.ty, ty, value.at);
            r.l.scalar(ty.at(value))
        }
        Rvalue::BitCast(_, _, operand) => {
            let value = r.scalar(operand);
            let value = scalars::reinterpret(&mut r.l, value.ty, ty, value.at);
            r.l.scalar(ty.at(value))
        }

        Rvalue::Load(place) => load(r, local, place),
        Rvalue::AddressOf(place) => address_of(r, local, place),
        Rvalue::VariantAt(place) => variant_at(r, local, place),
        Rvalue::Construct(own, variant, fields) => construct(r, local, own, variant, fields),
        Rvalue::Extract(Operand::Copy(other), variant, index) => {
            extract(r, local, other, variant, index)
        }
        Rvalue::VariantOf(Operand::Copy(other)) => variant_of(r, local, other),

        Rvalue::SizeOf(own) => size_of(r, local, own),
        Rvalue::AlignOf(own) => align_of(r, local, own),
        Rvalue::SizeFrom(GenericArg::TablePart(pointer, index)) => {
            let table = callees::part(r, pointer, index);
            WORD.at(lookups::size_in(&mut r.l, table))
        }
        Rvalue::AlignFrom(GenericArg::TablePart(pointer, index)) => {
            let table = callees::part(r, pointer, index);
            WORD.at(lookups::align_in(&mut r.l, table))
        }
        Rvalue::IsSame(GenericArg::FromTable(left), GenericArg::FromTable(right)) => {
            FLAG.at(callees::is_same(r, left, right))
        }
        Rvalue::ConstValue(term) => const_value(r, local, term),
        Rvalue::TablePointer(term) => WORD.at(callees::vtable(r, term)),
        Rvalue::FunctionPointer(function) => WORD.at(callees::descriptor(r, function)),
        Rvalue::CFunctionPointer(id) => WORD.at(scalars::symbol(&mut r.l, Symbol::Function(id), 0)),
        Rvalue::StaticPointer(id) => WORD.at(scalars::symbol(&mut r.l, Symbol::Static(id), 0)),
        Rvalue::ThreadLocalPointer(id) => {
            WORD.at(scalars::symbol(&mut r.l, Symbol::ThreadLocal(id), 1))
        }

        Rvalue::Intrinsic(name, operands) => intrinsic(r, local, name, operands),
        _ => WORD.at(r.l.decline()),
    }
}

#[inline(always)]
#[total]
fn has_long_side(from: Ty, to: Type) -> bool {
    to == TWO_WORDS || long::sign_of(from).is_some()
}

#[inline(always)]
#[total]
fn signs(from: Ty, to: Ty) -> Signs
    ensures { result ≡ signs_of from to }
{
    Signs {
        from: long::sign_of(from),
        to: long::sign_of(to),
    }
}

/// MIR faults if any but an integer of 128 bits has a high word.
#[inline(always)]
pub fn constant<level l>(r: &mut Reader<'_, '_>, own: Ty, low: u64, high: u64) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures reads {
        (bits : ℕ)
        → bits ≡ low + 2 ^ 64 * high
        → ReadsOperand r.old r.new (Mir.constant (ty_of own) bits) result
    }
    ensures among {
        (bits : ℕ)
        → bits ≡ low + 2 ^ 64 * high
        → ReadsAmong r.old r.new (Mir.constant (ty_of own) bits) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Some(_) = long::sign_of(own) {
        return long::literal(&mut r.l, low, high);
    }
    let ty = r.ty(own);
    if may_be_long(r.layouts, own, ty) {
        r.l.decline();
        return EMPTY.at(NONE);
    }
    scalars::literal(&mut r.l, ty, low)
}

#[inline(always)]
fn may_be_long(layouts: &Layouts<'_>, own: Ty, ty: Type) -> bool
    ensures {
        result ≡ false
        → (¬ (ty ≡ two_words)) ⊎ IsCompound layouts.now ((answers_of layouts.now).shape own)
    }
{
    ty == TWO_WORDS && names_scalar(layouts, layouts.shape(own))
}

#[inline(always)]
fn intrinsic<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    name: Intrinsic<'_>,
    operands: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ComputesValue r.old r.new local
          (Mir.assign local
            (Mir.intrinsic (intrinsic_of name) (map operand_of operands)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Intrinsic::Wide(operator, pair) = name {
        return with_two_results(r, local, operator, pair, operands);
    }
    if let Intrinsic::BlackBox(own) = name {
        return black_box(r, local, own, operands);
    }
    if let Intrinsic::Transmute(from, to) = name {
        return transmute(r, local, from, to, operands);
    }
    on_arguments(r, local, name, operands)
}

fn on_arguments<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    name: Intrinsic<'_>,
    operands: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ComputesValue r.old r.new local
          (Mir.assign local
            (Mir.intrinsic (intrinsic_of name) (map operand_of operands)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = r.home(local).ty;
    let accessed = accessed(r, &name);
    r.list(operands);
    let room = r.room(local);
    intrinsics::any_intrinsic(&mut r.l, name, accessed, ty, room)
}

/// In memory it is a copy, which mustn't be of the local itself.
fn transmute<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    from: Ty,
    to: Ty,
    operands: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ComputesValue r.old r.new local
          (Mir.assign local
            (Mir.intrinsic (Mir.transmute (ty_of from) (ty_of to)) (map operand_of operands)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = r.home(local).ty;
    if ty.form != Form::Memory {
        return on_arguments(r, local, Intrinsic::Transmute(from, to), operands);
    } else if starts_with(operands.copy(), local) {
        return WORD.at(r.l.decline());
    }
    r.list(operands);
    let room = r.room(local);
    intrinsics::repeat_argument(&mut r.l, ty, room)
}

fn starts_with(mut operands: List<'_, Operand>, local: Local) -> bool
    ensures { result ≡ false → ¬ (map operand_of operands ≡ [ Mir.copy local ]) }
{
    match operands.next() {
        Some(Operand::Copy(first)) => first == local,
        _ => false,
    }
}

/// It hides nothing from this backend.
fn black_box<level l>(
    r: &mut Reader<'_, '_>,
    _local: Local,
    _own: Ty,
    mut operands: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ComputesValue r.old r.new _local
          (Mir.assign _local
            (Mir.intrinsic (Mir.black_box (ty_of _own)) (map operand_of operands)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match operands.next() {
        Some(first) => r.operand(first),
        None => WORD.at(r.l.decline()),
    }
}

fn with_two_results<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    operator: WideOp,
    pair: Ty,
    operands: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ComputesValue r.old r.new local
          (Mir.assign local (
            Mir.intrinsic
              (intrinsic_of (Intrinsic_variants_.Wide operator pair))
              (map operand_of operands)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let home = r.home(local);
    let shape = r.layouts.shape(home.declared).unwrap();
    let Some(found) = r.layouts.find_shape(shape) else {
        return WORD.at(r.l.decline());
    };
    let Some(places) = wide::places(found) else {
        return WORD.at(r.l.decline());
    };
    let sign = wide::first_sign(r.layouts, shape);
    r.list(operands);
    wide::pair(&mut r.l, operator, home.ty, places, sign)
}

#[inline(always)]
fn accessed<level l>(r: &mut Reader<'_, '_>, name: &Intrinsic<'_>) -> Type
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsAccessed r.old r.new name.now result }
    ensures exists { GoesOn r.old r.new × IsType result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match intrinsics::accessed_type(name) {
        Some(own) => r.ty(own),
        None => EMPTY,
    }
}

#[inline(always)]
fn load<level l>(r: &mut Reader<'_, '_>, local: Local, place: Place<'_>) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.assign local (Mir.load (place_of place))) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let home = r.home(local);
    let (from, _) = places::place(r, place);
    halves::load(&mut r.l, home.ty, from, home.is_whole, NO_DOUBLES)
}

#[inline(always)]
fn address_of<level l>(r: &mut Reader<'_, '_>, local: Local, place: Place<'_>) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local
          (Mir.assign local (Mir.address_of (place_of place)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (address, _) = places::place(r, place);
    WORD.at(address::pointer(&mut r.l.b, address))
}

#[inline(always)]
fn variant_at<level l>(r: &mut Reader<'_, '_>, local: Local, place: Place<'_>) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local
          (Mir.assign local (Mir.variant_at (place_of place)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (address, known) = places::place(r, place);
    let Some(shape) = known else {
        return WORD.at(r.l.decline());
    };
    let Some(own) = r.layouts.find_shape(shape) else {
        return WORD.at(r.l.decline());
    };
    let whole = in_memory(address::pointer(&mut r.l.b, address));
    VARIANT.at(parts::variant(&mut r.l, whole, own))
}

#[inline(always)]
fn construct<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    own: Ty,
    variant: u32,
    mut fields: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ReadsValue r.old r.new local
          (Mir.assign local (Mir.construct (ty_of own) variant (map operand_of fields)))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let home = r.home(local);
    let shape = r.layouts.shape(home.declared).unwrap();
    let Some(found) = r.layouts.find_shape(shape) else {
        return WORD.at(r.l.decline());
    };
    for index in 0..fields.len() {
        let field = r.operand(fields.next().unwrap());
        let offset = places::offset(r, shape, variant, index as u64);
        parts::add_field(&mut r.l, low(offset), field);
    }
    parts::add_tag(&mut r.l, found, variant);
    let room = r.room(local);
    parts::construct(&mut r.l, home.ty, room)
}

#[inline(always)]
fn extract<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    other: Local,
    variant: u32,
    index: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ReadsValue r.old r.new local
          (Mir.assign local (Mir.extract (Mir.copy other) variant index))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = r.home(local).ty;
    let Some(home) = r.homes.find(other) else {
        return WORD.at(r.l.decline());
    };
    let shape = r.layouts.shape(home.declared).unwrap();
    let whole = r.operand(Operand::Copy(other));
    let offset = places::offset(r, shape, variant, index as u64);
    parts::part(&mut r.l, whole, low(offset), ty, NO_DOUBLES)
}

#[inline(always)]
fn variant_of<level l>(r: &mut Reader<'_, '_>, local: Local, other: Local) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires shaped { IsLaidOut r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.assign local (Mir.variant_of (Mir.copy other))) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(home) = r.homes.find(other) else {
        return WORD.at(r.l.decline());
    };
    let shape = r.layouts.shape(home.declared).unwrap();
    let Some(own) = r.layouts.find_shape(shape) else {
        return WORD.at(r.l.decline());
    };
    let whole = r.operand(Operand::Copy(other));
    VARIANT.at(parts::variant(&mut r.l, whole, own))
}

#[inline(always)]
fn const_value<level l>(r: &mut Reader<'_, '_>, local: Local, term: TermIndex) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.assign local (Mir.const_value term)) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(value) = mir::constant_of(&r.function.generics, term) else {
        return WORD.at(r.l.decline());
    };
    WORD.at(fold::constant(&mut r.l.b, value))
}

#[inline(always)]
fn size_of<level l>(r: &mut Reader<'_, '_>, local: Local, own: Ty) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.assign local (Mir.size_of (ty_of own))) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(shape) = r.layouts.shape(own) else {
        return WORD.at(r.l.decline());
    };
    WORD.at(fold::constant(&mut r.l.b, r.layouts.layout(shape).size()))
}

#[inline(always)]
fn align_of<level l>(r: &mut Reader<'_, '_>, local: Local, own: Ty) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsValue r.old r.new local (Mir.assign local (Mir.align_of (ty_of own))) result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(shape) = r.layouts.shape(own) else {
        return WORD.at(r.l.decline());
    };
    WORD.at(fold::constant(&mut r.l.b, r.layouts.layout(shape).align()))
}
