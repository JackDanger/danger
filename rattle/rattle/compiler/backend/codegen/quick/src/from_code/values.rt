// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types and values that instructions name.

ghost {
  from Rattle.flat.specs.Internal.Code.Entries use
    GoesOn, GoesOnTo, HoldsExisting, IsEntryFor, KnowsTypes, OnlyLooks
};
ghost { from Rattle.flat.specs.Internal.Code.Handle use Handle, tables_in, terms_in };
ghost { from Rattle.flat.specs.Internal.Code.Made use IsMade };
ghost { from Rattle.flat.specs.Internal.Code.Named use IsNamed };
ghost { from Rattle.flat.specs.Internal.Code.Reading use both, value_at };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    CanRead, KeepsValues, NamesType, OperandExists, SameText, TablesFit
};
ghost {
  from Rattle.flat.specs.Internal.Code.Values use
    FindsAlign, FindsField, FindsOffset, FindsShape, FindsType, IsSignOf, LaysOut, MakesNumber,
    Places, ReadsAddress, ReadsOperand
};
ghost { from Rattle.flat.specs.Internal.Existing use AddressExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use DatumExists, ScalarExists };
ghost { from Rattle.flat.specs.Internal.Types use IsType, IsWordType, is_scalar };
ghost { from Rattle.flat.types use data-Form as Form };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent, answers_of };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_or };

use crate::data::doubles::{Doubles, NO_DOUBLES, doubles_in};
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, EMPTY, Form, Type, WORD, names_scalar};
use crate::fold::{Address, address};
use crate::from_code::{Known, Reader, listed};
use crate::scalars;
use crate::scalars::long;
use crate::scalars::long::Signs;
use flat_ir::NONE;
use layout::ShapeId;
use specializer::Written;
use specializer::code::CONSTANT;
use specializer::terms::{SCALAR_COUNT, TermId};

#[inline(always)]
pub fn ty<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Type
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { FindsType (both r.old s.old) (both r.new s.new) term result }
    ensures exists {
        IsType result
        × GoesOn r.old r.new
        × (r.new.own ≡ record r.old.own { types = r.new.own.types })
    }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    type_of(r, s, term)
}

/// It may come before the parameters have.
#[inline(always)]
pub fn type_of<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Type
where
    l >= 1,
    logic l
    requires exist { KnowsTypes r.old }
    requires named { CanRead r.old s.old × NamesType r.old s.old term }
    ensures meaning { FindsType (both r.old s.old) (both r.new s.new) term result }
    ensures exists { IsType result × OnlyLooks r.old r.new }
    ensures same { SameText s.old s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match r.own.types.find(term) {
        Some(known) if known.ty.size > 0 || term == 0 => known.ty,
        _ => look_up(r, s, term),
    }
}

/// Of a type that has been looked up.
#[inline(always)]
pub fn doubles(r: &Reader, term: TermId) -> Doubles {
    if !r.has_doubles {
        return NO_DOUBLES;
    }
    match r.own.types.find(term) {
        Some(known) => known.doubles,
        None => NO_DOUBLES,
    }
}

/// It is good until another type is laid out. Declines a type that has none.
#[inline(always)]
pub fn shape<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Option<ShapeId>
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { FindsShape (both r.old s.old) (both r.new s.new) term result }
    ensures current { IfSome result (IsCurrent (terms_in s.new).layouts) }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let found = laid_out(s, term);
    r.l.is_supported &= found.is_some();
    found
}

/// The same, and it declines a type that has no fields.
#[inline(always)]
pub fn composite<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Option<ShapeId>
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { FindsShape (both r.old s.old) (both r.new s.new) term result }
    ensures fields {
        IfSome result λ id. is_some ((answers_of (terms_in s.new).layouts).get id) ≡ true
    }
    ensures current { IfSome result (IsCurrent (terms_in s.new).layouts) }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let found = shape(r, s, term)?;
    let has_fields = s.layouts().find_shape(found).is_some();
    r.l.is_supported &= has_fields;
    if has_fields { Some(found) } else { None }
}

#[inline(always)]
pub fn laid_out<level l>(s: &mut Written<'_, '_>, term: TermId) -> Option<ShapeId>
where
    l >= 1,
    logic l
    requires { IsNamed (tables_in s.old) s.old.code term }
    ensures meaning { LaysOut s.old s.new term result }
    ensures current { IfSome result (IsCurrent (terms_in s.new).layouts) }
    ensures same { SameText s.old s.new }
{
    if term < SCALAR_COUNT {
        None
    } else {
        s.show();
        s.laid_out(term)
    }
}

#[inline(never)]
fn look_up<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Type
where
    l >= 1,
    logic l
    requires exist { KnowsTypes r.old }
    requires named { CanRead r.old s.old × NamesType r.old s.old term }
    ensures meaning { FindsType (both r.old s.old) (both r.new s.new) term result }
    ensures exists { IsType result × OnlyLooks r.old r.new }
    ensures same { SameText s.old s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let shape = laid_out(s, term);
    let ty = r.l.shaped_type(s.layouts(), shape);
    if r.l.is_supported {
        let doubles = if r.has_doubles && ty.form == Form::Words {
            doubles_in(s.layouts(), shape)
        } else {
            NO_DOUBLES
        };
        r.own.types.remember(term, Known { ty, doubles });
    }
    ty
}

pub fn align<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> u64
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { FindsAlign (both r.old s.old) (both r.new s.new) term result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if term < SCALAR_COUNT {
        return ty(r, s, term).size.max(1) as u64;
    }
    let Some(own) = shape(r, s, term) else {
        return 1;
    };
    s.layouts().layout(own).align()
}

/// Declines a type that is too large for a value.
#[inline(always)]
pub fn offset<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    term: TermId,
    variant: u32,
    index: u32,
) -> u64
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { FindsOffset (both r.old s.old) (both r.new s.new) term variant index result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    ty(r, s, term);
    offset_in_place(r, s, term, variant, index)
}

/// What a pointer leads to may have any size.
#[inline(always)]
pub fn offset_in_place<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    term: TermId,
    variant: u32,
    index: u32,
) -> u64
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { FindsField (both r.old s.old) (both r.new s.new) term variant index result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let found = placed(s, term, variant, index);
    r.l.is_supported &= found.is_some();
    found.unwrap_or(0)
}

#[inline(always)]
fn placed<level l>(s: &mut Written<'_, '_>, term: TermId, variant: u32, index: u32) -> Option<u64>
where
    l >= 1,
    logic l
    requires { IsNamed (tables_in s.old) s.old.code term }
    ensures meaning { Places s.old s.new term variant index result }
    ensures same { SameText s.old s.new }
{
    if term < SCALAR_COUNT {
        None
    } else {
        s.show();
        s.offset(term, variant, index)
    }
}

#[inline(always)]
pub fn value<level l>(r: &mut Reader, s: &mut Written<'_, '_>, operand: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old operand }
    ensures reads { ReadsOperand (both r.old s.old) (both r.new s.new) operand result }
    ensures exists { GoesOnTo r.old r.new result × IsEntryFor r.new operand result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if operand < CONSTANT {
        computed(r, operand)
    } else {
        constant(r, s, operand)
    }
}

#[inline(always)]
fn computed<level l>(r: &Reader, position: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.now }
    requires inside { (position < length r.now.own.values) × IsMade r.now.own.values position }
    ensures is { result ≡ value_at r.now position }
    ensures reads {
        (s : Handle)
        → position < 2 ^ 31
        → ReadsOperand (both r.now s) (both r.now s) position result
    }
    ensures exists { DatumExists r.now.l result }
{
    r.own.values.item(position)
}

fn constant<level l>(r: &mut Reader, s: &mut Written<'_, '_>, operand: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old × OperandExists r.old s.old operand × (2 ^ 31 ≤ operand)
    }
    ensures meaning {
        2 ^ 31 ≤ operand → ReadsOperand (both r.old s.old) (both r.new s.new) operand result
    }
    ensures exists { GoesOnTo r.old r.new result × IsEntryFor r.new operand result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let it = s.store().constants.item(operand - CONSTANT);
    let own = ty(r, s, it.ty);
    if r.l.is_supported {
        number(r, s, it.ty, own, it.bits, 0)
    } else {
        EMPTY.at(NONE)
    }
}

/// A constant, from its type and its words. Only an integer of 128 bits has a high one.
#[inline(always)]
pub fn number<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    term: TermId,
    ty: Type,
    low: u64,
    high: u64,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures ty { result.ty ≡ ty }
    ensures meaning { MakesNumber (both r.old s.old) (both r.new s.new) term low high result }
    ensures unset { ty.form ≡ Form.Memory → result.at ≡ 0xFFFF_FFFF }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if ty != TWO_WORDS {
        return scalars::literal(&mut r.l, ty, low);
    } else if long_sign(term).is_some() {
        return long::literal(&mut r.l, low, high);
    }
    let shape = laid_out(s, term);
    r.l.is_supported &= !names_scalar(s.layouts(), shape);
    ty.at(NONE)
}

/// Whether it is signed, if it is known to be an integer of 128 bits.
#[inline(always)]
#[total]
pub fn long_sign(term: TermId) -> Option<bool>
    ensures { IsSignOf term result }
{
    match specializer::terms::scalar(term) {
        Some(ty) => long::sign_of(ty),
        None => None,
    }
}

/// The same, of the two types of a cast.
#[inline(always)]
#[total]
pub fn long_signs(from: TermId, to: TermId) -> Signs
    ensures { IsSignOf from result.from × IsSignOf to result.to }
{
    Signs {
        from: long_sign(from),
        to: long_sign(to),
    }
}

#[inline(always)]
pub fn scalar<level l>(r: &mut Reader, s: &mut Written<'_, '_>, operand: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old operand }
    ensures reads { ReadsOperand (both r.old s.old) (both r.new s.new) operand result }
    ensures is_scalar { r.new.l.is_supported ≡ true → is_scalar result.ty.form ≡ true }
    ensures exists { GoesOn r.old r.new × ScalarExists r.new.l result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let found = value(r, s, operand);
    r.l.scalar(found)
}

/// An address, an index or a count.
#[inline(always)]
pub fn word<level l>(r: &mut Reader, s: &mut Written<'_, '_>, operand: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old operand }
    ensures reads { ReadsOperand (both r.old s.old) (both r.new s.new) operand result }
    ensures is_word { r.new.l.is_supported ≡ true → IsWordType result.ty }
    ensures exists { GoesOn r.old r.new × ScalarExists r.new.l result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let found = value(r, s, operand);
    if found.ty.is_word() {
        found
    } else {
        WORD.at(r.l.decline())
    }
}

#[inline(always)]
pub fn address<level l>(r: &mut Reader, s: &mut Written<'_, '_>, pointer: u32) -> Address
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old pointer }
    ensures meaning { ReadsAddress (both r.old s.old) (both r.new s.new) pointer result }
    ensures exists { GoesOn r.old r.new × AddressExists r.new.l.b result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let pointer = word(r, s, pointer).at;
    address::address(&r.l.b, pointer)
}

pub fn variable_type(r: &Reader, s: &Written<'_, '_>, variable: u32) -> TermId
    requires { CanRead r.now s.now × (variable < r.now.code.variables.len) }
    ensures { get_or (tables_in s.now).lists (r.now.code.variables.start + variable) 0 ≡ result }
{
    listed(s, r.code.variables.start + variable)
}
