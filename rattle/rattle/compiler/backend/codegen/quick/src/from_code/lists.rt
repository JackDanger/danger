// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instructions that may build a large value where it is going.

ghost { from Rattle.flat.specs.Internal.Code.Computing use ComputesFor, GetsArgument, Lists };
ghost {
  from Rattle.flat.specs.Internal.Code.Entries use GoesOn, GoesOnTo, GoesOnWith, HoldsExisting
};
ghost { from Rattle.flat.specs.Internal.Code.Lending use is_private };
ghost { from Rattle.flat.specs.Internal.Code.Loans use FindsRoom, IsGivenFor };
ghost { from Rattle.flat.specs.Internal.Code.Others use CopiesAs };
ghost { from Rattle.flat.specs.Internal.Code.Reading use both, owner_at };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    IsFitting, KeepsValues, MayPass, OperandExists, TablesFit, row_total
};
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating use IsCopying };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.flat.types use data-Form as Form };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from Rattle.specializer_rules.specs.Building use has_list };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code };

use crate::calls;
use crate::calls::{Callee, passing};
use crate::data::{Datum, EMPTY, Form, Type, WORD, parts};
use crate::from_code::{Owner, Reader, listed, loans, name_callee, rooms, values};
use flat_ir::{ANY, NONE, Value, low};
use specializer::Written;
use specializer::code::{CONSTANT, Instruction};
use x64_backend::Passing;

pub fn construct<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> (Datum, bool)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { IsFitting r.old s.old position it × (op_of it.op ≡ Code.construct) }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.construct)
          ty result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if values::shape(r, s, it.ty).is_none() {
        return (EMPTY.at(NONE), false);
    }
    let mut is_lent = false;
    for index in 0..it.b {
        let source = listed(s, it.a + index);
        let field = values::value(r, s, source);
        let offset = values::offset(r, s, it.ty, it.c, index);
        is_lent |= may_change(r, source, field);
        parts::add_field(&mut r.l, low(offset), field);
    }
    if let Some(shape) = values::composite(r, s, it.ty) {
        parts::add_tag(&mut r.l, s.layouts().known_shape(shape), it.c);
    }

    let room = if ty.form == Form::Memory {
        loans::destination(r, s, position, !is_lent, !is_lent)
    } else {
        ANY
    };
    (parts::construct(&mut r.l, ty, room), room != ANY)
}

/// As many copies of the operand as the type holds.
pub fn repeat<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> (Datum, bool)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { IsFitting r.old s.old position it × (op_of it.op ≡ Code.other) }
    ensures meaning {
        (name : Mir.Intrinsic)
        → IsCopying name
        → CopiesAs
            (both r.old s.old)
            (both r.new s.new)
            it position ty
            (Mir.assign 0 (Mir.intrinsic name []))
            result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if it.b != 1 {
        return (WORD.at(r.l.decline()), false);
    }
    let source = listed(s, it.a);
    let element = values::value(r, s, source);
    let is_lent = may_change(r, source, element);
    let room = if ty.form == Form::Memory {
        loans::destination(r, s, position, !is_lent, !is_lent)
    } else {
        ANY
    };
    (parts::repeat(&mut r.l, ty, element, room), room != ANY)
}

/// It is in memory that something else may write.
#[inline(always)]
fn may_change(r: &Reader, source: u32, value: Datum) -> bool
    requires { source < 2 ^ 31 → source < length r.now.own.owners }
    ensures {
        result ≡ false
        → (value.ty.form ≡ Form.Memory) × (source < 2 ^ 31)
        → is_private (owner_at r.now source) ≡ true
    }
{
    value.ty.form == Form::Memory
        && source < CONSTANT
        && !matches!(
            r.own.owners.item(source),
            Owner::Itself(_) | Owner::Short(..) | Owner::Caller(_)
        )
}

#[inline(always)]
pub fn call<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
) -> (Datum, bool)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { IsFitting r.old s.old position it × (op_of it.op ≡ Code.call) }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.call)
          ty result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (id, generic_args) = name_callee(r, s, it, position);
    r.l.is_supported &= generic_args.len == 0;
    arguments(r, s, it, position, 0);
    let room = room_for_result(r, s, ty, position);
    let (callee, doubles) = (Callee::Function(id, ANY), values::doubles(r, it.ty));
    let way = calls::returning(ty);
    let given = room_or_ending(r, ty, way, room, position);
    let value = calls::call(&mut r.l, callee, ty, way, given, doubles);
    (value, room != ANY)
}

/// The result may take the place of an argument that nothing else needs.
#[inline(always)]
fn room_or_ending(r: &Reader, ty: Type, way: Passing, room: Value, position: u32) -> Value
    requires { HoldsExisting r.now × IsType ty × ValueExists r.now.l.b room }
    ensures meaning { IsGivenFor r.now position ty way room result }
    ensures exists { ValueExists r.now.l.b result }
{
    if room == ANY && ty.form == Form::Memory && way == Passing::Address {
        rooms::ending(r, ty.size, position)
    } else {
        room
    }
}

#[inline(always)]
pub fn room_for_result<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    ty: Type,
    position: u32,
) -> Value
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × (position < row_total r.old) }
    ensures finds { FindsRoom (both r.old s.old) (both r.new s.new) position true false result }
    ensures is_large { ¬ (result ≡ 0) → ty.form ≡ Form.Memory }
    ensures exists { GoesOnWith r.old r.new result }
    ensures same { MayPass r.old s.old r.new s.new position (¬ (result ≡ 0)) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if ty.form == Form::Memory {
        loans::destination(r, s, position, true, false)
    } else {
        ANY
    }
}

/// Lists the operands from `first` on.
pub fn arguments<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    first: u32,
)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        IsFitting r.old s.old position it × (has_list (op_of it.op) ≡ true) × (first ≤ it.b)
    }
    ensures meaning { Lists (both r.old s.old) (both r.new s.new) it position first }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    for index in it.a + first..it.a + it.b {
        let source = listed(s, index);
        let value = argument(r, s, source);
        r.l.arguments.push((value, passing(value.ty)));
    }
}

/// Copies it if MIR could reach it.
#[inline(always)]
fn argument<level l>(r: &mut Reader, s: &mut Written<'_, '_>, source: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old source }
    ensures meaning { GetsArgument (both r.old s.old) (both r.new s.new) source result }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = values::value(r, s, source);
    if value.ty.form != Form::Memory || value.at == NONE {
        return value;
    }
    match r.own.owners.item(source) {
        Owner::Program => loans::copied(&mut r.l, value),
        Owner::Variable(_) | Owner::Itself(_) | Owner::Short(..) | Owner::Caller(_) | Owner::Gone =>
            value,
    }
}
