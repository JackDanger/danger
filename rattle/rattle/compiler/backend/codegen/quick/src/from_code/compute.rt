// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instructions that give a value.

ghost { from Rattle.flat.specs.Internal.Code.Computing use Computes, ComputesFor, ComputesIf };
ghost { from Rattle.flat.specs.Internal.Code.Entries use GoesOnTo, GoesOnWith, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Code.Handle use tables_in };
ghost { from Rattle.flat.specs.Internal.Code.Named use NamesBelow };
ghost { from Rattle.flat.specs.Internal.Code.Reading use both, frame_in, word_type };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    GivesValue, IsFitting, KeepsValues, MayPass, NamesType, OperandExists, TablesFit
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Types use Checks, IsType };
ghost { from Rattle.mir.specs.Meaning use binary_op_of, unary_op_of };
ghost { from Rattle.specializer.specs.Inside use IsConstant };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from Rattle.specializer.types use code-Op as Op };
ghost { from Rattle.specializer_rules.specs.Building use can_be_read };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code };
ghost { from RattleSpecializer.Meaning use at };

use crate::data::memory::in_memory;
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, Form, Lowerer, Type, WORD, halves, parts};
use crate::fold::address;
use crate::from_code::{Reader, lists, others, values, vectors};
use crate::scalars::{intrinsics, long};
use crate::{data, fold, scalars};
use flat_ir::{ANY, Value, low};
use mir::{BinaryOp, UnaryOp};
use specializer::Written;
use specializer::code::{CONSTANT, Instruction, Op};

const VARIANT: Type = Type {
    form: Form::Unsigned,
    size: 4,
};

/// Also says whether the value is where the next instruction puts it.
#[inline(always)]
pub fn compute<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
) -> (Datum, bool)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { IsFitting r.old s.old position it }
    requires named { can_be_read (op_of it.op) ≡ true }
    ensures meaning { Computes (both r.old s.old) (both r.new s.new) it position result.0 result.1 }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures extracts_a_row { r.new.l.is_supported ≡ true → it.op ≡ Op.Extract → it.a < 2 ^ 31 }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match it.op {
        Op::Field => return (WORD.at(field(r, s, it, position)), false),
        Op::Element => return (WORD.at(element(r, s, it, position)), false),
        Op::Further => return (WORD.at(further(r, s, it, position)), false),
        _ => {}
    }

    let ty = values::ty(r, s, it.ty);
    if !r.l.is_supported {
        return (WORD.at(ANY), false);
    }

    let value = match it.op {
        Op::Construct => return lists::construct(r, s, it, ty, position),
        Op::Call => return lists::call(r, s, it, ty, position),
        Op::Other => return others::other(r, s, it, ty, position),

        Op::Get => get(r, s, it, ty, position),
        Op::Load => load(r, s, it, ty, position),
        Op::Binary(operator) => binary(r, s, it, ty, position, operator),
        Op::Unary(operator) => unary(r, s, it, ty, position, operator),
        Op::Cast => cast(r, s, it, ty, position),
        Op::TruncatingCast => truncate(r, s, it, ty, position),
        Op::Addr => addr(r, s, it, ty, position),
        Op::WithAddr => with_addr(r, s, it, ty, position),
        Op::Extract if it.a < CONSTANT => extract(r, s, it, ty, position),
        Op::VariantOf if it.a < CONSTANT => variant_of(r, s, it, ty, position),
        Op::VariantAt => variant_at(r, s, it, ty, position),
        Op::Literal => literal(r, s, it, ty, position),
        Op::SizeOf => size_of(r, s, it, ty, position),
        Op::AlignOf => align_of(r, s, it, ty, position),
        Op::ConstValue => const_value(r, s, it, ty, position),
        _ => WORD.at(r.l.decline()),
    };
    (value, false)
}

/// The value itself, which has to be of this type.
#[inline(always)]
pub fn typed(l: &mut Lowerer, value: Datum, ty: Type) -> Datum
    ensures meaning { Checks l.old l.new ((result ≡ value) × (value.ty ≡ ty)) }
    ensures exists {
        (result ≡ value) × (l.new ≡ record l.old { is_supported = l.new.is_supported })
    }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    l.is_supported &= value.ty == ty;
    value
}

// MIR doesn't evaluate an address that nothing uses, so it may be ill typed.

#[inline(always)]
fn field<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> Value
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesIf
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ source. (at (frame_in source) position).op ≡ Code.field)
          (record { ty = word_type; at = result })
          false
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let start = values::address(r, s, it.a);
    let offset = values::offset_in_place(r, s, it.c, it.b >> 16, it.b % 0x1_0000);
    let reached = address::advance(&mut r.l.b, start, offset);
    address::pointer(&mut r.l.b, reached)
}

#[inline(always)]
fn element<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
) -> Value
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old × OperandExists r.old s.old it.a × OperandExists r.old s.old it.b
    }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesIf
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ source. (at (frame_in source) position).op ≡ Code.element)
          (record { ty = word_type; at = result })
          false
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let start = values::address(r, s, it.a);
    let index = values::word(r, s, it.b).at;
    let Some(shape) = values::shape(r, s, it.c) else {
        return ANY;
    };
    let stride = parts::stride(&mut r.l, s.layouts(), shape);
    let reached = address::index(&mut r.l.b, start, index, stride);
    address::pointer(&mut r.l.b, reached)
}

#[inline(always)]
fn further<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
) -> Value
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old × OperandExists r.old s.old it.a × OperandExists r.old s.old it.b
    }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesIf
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ source. (at (frame_in source) position).op ≡ Code.further)
          (record { ty = word_type; at = result })
          false
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let start = values::address(r, s, it.a);
    let count = values::word(r, s, it.b).at;
    let size = values::ty(r, s, it.c).size;
    let reached = address::index(&mut r.l.b, start, count, size as u64);
    address::pointer(&mut r.l.b, reached)
}

#[inline(always)]
fn get<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × (it.c < r.old.code.variables.len) }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.get)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let variable = r.variable(it.c);
    if vectors::is_vector(r, s, it.c, variable) {
        let value = data::vectors::get(&mut r.l, variable.at);
        return typed(&mut r.l, value, ty);
    } else if vectors::is_pair(r, s, it.c, variable) {
        let value = data::halves::get(&mut r.l, variable);
        return typed(&mut r.l, value, ty);
    }
    let value = r.l.get(variable);
    typed(&mut r.l, value, ty)
}

#[inline(always)]
fn load<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.load)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let loaded = values::ty(r, s, it.c);
    let is_whole = vectors::is_whole(r, s, it.c, ty);
    let from = values::address(r, s, it.a);
    let doubles = values::doubles(r, it.c);
    let value = halves::load(&mut r.l, ty, from, is_whole, doubles);
    typed(&mut r.l, value, loaded)
}

#[inline(always)]
fn binary<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    operator: BinaryOp,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old × OperandExists r.old s.old it.a × OperandExists r.old s.old it.b
    }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.binary (binary_op_of operator))
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (left, right) = (values::value(r, s, it.a), values::value(r, s, it.b));
    if !left.ty.is_scalar() {
        let value = long::binary(&mut r.l, operator, values::long_sign(it.c), left, right);
        return typed(&mut r.l, value, ty);
    }
    let value = scalars::binary(&mut r.l, operator, left, right);
    typed(&mut r.l, value, ty)
}

#[inline(always)]
fn unary<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    operator: UnaryOp,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.unary (unary_op_of operator))
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if ty == TWO_WORDS {
        return long_unary(r, s, it, ty, position, operator);
    }
    let value = values::scalar(r, s, it.a);
    let value = scalars::unary(&mut r.l, operator, value.ty, value.at);
    typed(&mut r.l, value, ty)
}

fn long_unary<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    operator: UnaryOp,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.unary (unary_op_of operator))
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = values::value(r, s, it.a);
    let value = long::unary(&mut r.l, operator, value);
    typed(&mut r.l, value, ty)
}

fn long_cast<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. (op ≡ Code.cast) ⊎ (op ≡ Code.truncating_cast))
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = values::value(r, s, it.a);
    long::cast(&mut r.l, values::long_signs(it.c, it.ty), value, ty)
}

/// Whether a cast is from or to an integer of 128 bits.
#[inline(always)]
fn casts_long(it: Instruction, ty: Type) -> bool {
    ty == TWO_WORDS || values::long_sign(it.c).is_some()
}

#[inline(always)]
fn cast<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.cast)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if casts_long(it, ty) {
        return long_cast(r, s, it, ty, position);
    }
    let value = values::scalar(r, s, it.a);
    let value = scalars::convert(&mut r.l, value.ty, ty, value.at);
    r.l.scalar(ty.at(value))
}

#[inline(always)]
fn truncate<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.truncating_cast)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if casts_long(it, ty) {
        return long_cast(r, s, it, ty, position);
    }
    let value = values::scalar(r, s, it.a);
    let value = scalars::truncate(&mut r.l, value.ty, ty, value.at);
    r.l.scalar(ty.at(value))
}

#[inline(always)]
fn addr<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.addr)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let pointer = values::word(r, s, it.a).at;
    typed(&mut r.l, WORD.at(pointer), ty)
}

#[inline(always)]
fn with_addr<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old × OperandExists r.old s.old it.a × OperandExists r.old s.old it.b
    }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.with_addr)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (pointer, address) = (values::word(r, s, it.a).at, values::word(r, s, it.b).at);
    let value = intrinsics::expose(&mut r.l, pointer, address);
    typed(&mut r.l, WORD.at(value), ty)
}

#[inline(always)]
fn extract<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a × (it.a < 2 ^ 31) }
    requires named { GivesValue r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. (op ≡ Code.extract) × (it.a < 2 ^ 31))
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (whole, term) = (values::value(r, s, it.a), r.at(s, it.a).ty);
    let offset = values::offset(r, s, term, it.b >> 16, it.b % 0x1_0000);
    let doubles = values::doubles(r, it.ty);
    parts::part(&mut r.l, whole, low(offset), ty, doubles)
}

#[inline(always)]
fn variant_of<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a × (it.a < 2 ^ 31) }
    requires named { GivesValue r.old s.old it.a }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. (op ≡ Code.variant_of) × (it.a < 2 ^ 31))
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (whole, term) = (values::value(r, s, it.a), r.at(s, it.a).ty);
    let Some(shape) = values::composite(r, s, term) else {
        return VARIANT.at(ANY);
    };
    let value = parts::variant(&mut r.l, whole, s.layouts().known_shape(shape));
    typed(&mut r.l, VARIANT.at(value), ty)
}

#[inline(always)]
fn variant_at<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old it.a }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.variant_at)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let whole = in_memory(values::word(r, s, it.a).at);
    let Some(shape) = values::composite(r, s, it.c) else {
        return VARIANT.at(ANY);
    };
    let value = parts::variant(&mut r.l, whole, s.layouts().known_shape(shape));
    typed(&mut r.l, VARIANT.at(value), ty)
}

#[inline(always)]
fn literal<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside {
        TablesFit r.old s.old
        × IsConstant (tables_in s.old) it.a
        × IsConstant (tables_in s.old) it.b
    }
    requires named { NamesType r.old s.old it.ty }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.literal)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let low = s.store().bits(it.a).unwrap();
    let high = s.store().bits(it.b).unwrap();
    values::number(r, s, it.ty, ty, low, high)
}

#[inline(always)]
fn size_of<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.size_of)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let size = values::ty(r, s, it.c).size;
    let value = fold::constant(&mut r.l.b, size as u64);
    typed(&mut r.l, WORD.at(value), ty)
}

fn const_value<level l>(
    r: &mut Reader,
    s: &Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires named { (count : ℕ) → NamesBelow (tables_in s.now) s.now.code count → it.c < count }
    ensures meaning {
        ComputesFor
          (both r.old s.now)
          (both r.new s.now)
          it position
          (λ op. op ≡ Code.const_value)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { r.new ≡ record r.old { l = r.new.l } }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let number = s.number(it.c);
    let value = fold::constant(&mut r.l.b, number);
    typed(&mut r.l, WORD.at(value), ty)
}

#[inline(always)]
fn align_of<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old it.c }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.align_of)
          ty result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let align = values::align(r, s, it.c);
    let value = fold::constant(&mut r.l.b, align);
    typed(&mut r.l, WORD.at(value), ty)
}
