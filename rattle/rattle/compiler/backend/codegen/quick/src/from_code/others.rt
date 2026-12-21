// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statements that the specializer only copies.

ghost { from Rattle.flat.specs.Internal.Code.Computing use ComputesFor };
ghost { from Rattle.flat.specs.Internal.Code.Entries use GoesOn, GoesOnTo, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Code.Handle use Handle, tables_in };
ghost {
  from Rattle.flat.specs.Internal.Code.Others use
    AreSignsOf, CopiesAs, IsInexact, IsStoredIn, MentionsTwo, ReadsFirst
};
ghost { from Rattle.flat.specs.Internal.Code.Reading use both };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    FirstExists, IsFitting, KeepsValues, LeafExists, MayPass, NamesType, TablesFit, calls_by_operand
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use ScalarExists };
ghost { from Rattle.flat.specs.Internal.Operating use is_repeat };
ghost { from Rattle.flat.specs.Internal.Operating.Intrinsics use accessed_by };
ghost { from Rattle.flat.specs.Internal.Types use IsType, IsWordType, is_scalar };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, intrinsic_of };
ghost { from Rattle.mir.types use operator-Intrinsic as Intrinsic_variants_ };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from Rattle.specializer.types use code-Instruction as Rows_Instruction_, code-Op as Op };
ghost { from Rattle.specializer_rules.specs.Building use has_list };
ghost { from RattleLanguage.Options use is_some };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code };
ghost { from RattleSpecializer.Leaves use callee_parts, gap, intrinsic_parts };
ghost { from native.List use get_or };

use crate::calls::{Callee, by_size, lookups, returning};
use crate::data::doubles::NO_DOUBLES;
use crate::data::{Datum, EMPTY, Form, Type, WORD, memory};
use crate::from_code::compute::typed;
use crate::from_code::{Reader, listed, lists, loans, roads, values};
use crate::scalars::long::Signs;
use crate::scalars::{intrinsics, long, wide};
use crate::{calls, scalars};
use flat_ir::{ANY, NONE};
use mir::{BulkOp, FunctionRef, GenericArg, Intrinsic, Rvalue, Statement, Ty, WideOp};
use object::Symbol;
use specializer::Written;
use specializer::code::Instruction;

pub fn other<level l>(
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
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        ComputesFor
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ op. op ≡ Code.other)
          ty result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = match stored(s, it.c) {
        Statement::Assign(_, Rvalue::StaticPointer(id)) => {
            let address = scalars::symbol(&mut r.l, Symbol::Static(id), 0);
            typed(&mut r.l, WORD.at(address), ty)
        }
        Statement::Assign(_, Rvalue::ThreadLocalPointer(id)) => {
            let address = scalars::symbol(&mut r.l, Symbol::ThreadLocal(id), 1);
            typed(&mut r.l, WORD.at(address), ty)
        }
        Statement::Assign(_, Rvalue::CFunctionPointer(id)) => {
            let address = scalars::symbol(&mut r.l, Symbol::Function(id), 0);
            typed(&mut r.l, WORD.at(address), ty)
        }
        Statement::Assign(_, Rvalue::FunctionPointer(function)) => {
            function_pointer(r, ty, function)
        }
        Statement::Assign(_, Rvalue::SizeFrom(GenericArg::TablePart(_, index))) => {
            size_of_part(r, s, it, ty, position, index)
        }
        Statement::Assign(_, Rvalue::AlignFrom(GenericArg::TablePart(_, index))) => {
            align_of_part(r, s, it, ty, position, index)
        }
        Statement::Assign(_, Rvalue::RoundingCast(..)) => {
            if casts_long(s, it) {
                return (long_cast(r, s, it, ty, position), false);
            }
            let first = first_scalar(r, s, it);
            let value = scalars::convert(&mut r.l, first.ty, ty, first.at);
            r.l.scalar(ty.at(value))
        }
        Statement::Assign(_, Rvalue::SaturatingCast(..)) => {
            if casts_long(s, it) {
                return (long_cast(r, s, it, ty, position), false);
            }
            let first = first_scalar(r, s, it);
            let value = scalars::saturate(&mut r.l, first.ty, ty, first.at);
            r.l.scalar(ty.at(value))
        }
        Statement::Assign(_, Rvalue::MulAdd(..)) => {
            lists::arguments(r, s, it, position, 0);
            intrinsics::mul_add_arguments(&mut r.l, ty)
        }
        Statement::Assign(_, Rvalue::ChooseBits(..)) => {
            let first = first_scalar(r, s, it);
            typed(&mut r.l, first, ty)
        }
        Statement::Assign(_, Rvalue::BitCast(..)) => {
            let first = first_scalar(r, s, it);
            let value = scalars::reinterpret(&mut r.l, first.ty, ty, first.at);
            r.l.scalar(ty.at(value))
        }
        Statement::Assign(_, Rvalue::Intrinsic(Intrinsic::Repeat(_), _)) => {
            return lists::repeat(r, s, it, ty, position);
        }
        Statement::Assign(_, Rvalue::Intrinsic(Intrinsic::Transmute(from, to), _)) => {
            return transmute(r, s, it, ty, position, (from, to));
        }
        Statement::Assign(_, Rvalue::Intrinsic(Intrinsic::BlackBox(_), _)) => {
            black_box(r, s, it, ty, position)
        }
        Statement::Assign(_, Rvalue::Intrinsic(name, _)) => intrinsic(r, s, it, ty, position, name),
        Statement::Assign(_, Rvalue::Load(_)) => unaligned_load(r, s, it, ty, position),
        Statement::Bulk(_, op, _) => {
            lists::arguments(r, s, it, position, 0);
            if let BulkOp::CompareBytes = op {
                let order = intrinsics::compare_arguments(&mut r.l);
                typed(&mut r.l, order, ty)
            } else {
                intrinsics::bulk_arguments(&mut r.l, op);
                typed(&mut r.l, EMPTY.at(NONE), ty)
            }
        }
        Statement::Vector(_, op) => roads::operation(r, s, it, ty, position, op),
        Statement::Call(_, callee, _) => return call(r, s, it, ty, position, callee),
        _ => WORD.at(r.l.decline()),
    };
    (value, false)
}

pub fn stored<'a>(s: &Written<'_, 'a>, index: u32) -> Statement<'a>
    requires { LeafExists (tables_in s.now) index }
    ensures { IsStoredIn s.now index (statement_of result) }
{
    s.store().others[index as usize]
        .statement
        .clone()
        .next()
        .unwrap()
}

/// Only a function that isn't generic has a descriptor without a table.
fn function_pointer<level l>(r: &mut Reader, ty: Type, function: FunctionRef<'_>) -> Datum
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        (s : Handle) (it : Rows_Instruction_) (position : ℕ)
        → CopiesAs
            (both r.old s)
            (both r.new s)
            it position ty
            (Mir.assign 0
              (Mir.function_pointer (callee_parts (function_ref_of function)).left))
            result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { r.new ≡ record r.old { l = r.new.l } }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match function {
        FunctionRef::Function(id, arguments) if arguments.len() == 0 => {
            let address = lookups::plain_descriptor(&mut r.l, id);
            typed(&mut r.l, WORD.at(address), ty)
        }
        _ => WORD.at(r.l.decline()),
    }
}

fn size_of_part<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    index: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0 (Mir.size_from (Mir.table_part gap index)))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let whole = first_word(r, s, it).at;
    let size = lookups::size_of_part(&mut r.l, whole, index);
    typed(&mut r.l, WORD.at(size), ty)
}

fn align_of_part<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    index: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0 (Mir.align_from (Mir.table_part gap index)))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let whole = first_word(r, s, it).at;
    let align = lookups::align_of_part(&mut r.l, whole, index);
    typed(&mut r.l, WORD.at(align), ty)
}

/// The types that a cast mentions come after its operand.
#[inline(always)]
fn signs(s: &Written<'_, '_>, it: Instruction) -> Signs
    requires { MentionsTwo s.now it }
    ensures { AreSignsOf s.now it result }
{
    let from = it.list().end();
    values::long_signs(listed(s, from), listed(s, from + 1))
}

#[inline(always)]
fn casts_long(s: &Written<'_, '_>, it: Instruction) -> bool
    requires { MentionsTwo s.now it }
{
    let signs = signs(s, it);
    signs.from.is_some() || signs.to.is_some()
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
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it × MentionsTwo s.old it }
    ensures meaning {
        (left : Mir.Rvalue)
        → IsInexact left
        → CopiesAs
            (both r.old s.old)
            (both r.new s.new)
            it position ty
            (Mir.assign 0 left)
            result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let signs = signs(s, it);
    let source = listed(s, it.a);
    let value = values::value(r, s, source);
    long::floats::cast(&mut r.l, signs, value, ty)
}

fn intrinsic<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    name: Intrinsic<'_>,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside {
        IsFitting r.old s.old position it
        × (it.op ≡ Op.Other)
        × (is_some (accessed_by name) ≡ true → it.a + it.b < length (tables_in s.old).lists)
    }
    requires other { is_repeat name ≡ false }
    requires named {
        is_some (accessed_by name) ≡ true
        → NamesType r.old s.old (get_or (tables_in s.old).lists (it.a + it.b) 0)
    }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0 (Mir.intrinsic (intrinsic_parts (intrinsic_of name)).left []))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Intrinsic::Wide(operator, pair) = name {
        return with_two_results(r, s, it, ty, position, operator, pair);
    }
    // The types that it mentions come after the operands.
    let accessed = if intrinsics::accessed_type(&name).is_some() {
        let term = listed(s, it.list().end());
        values::ty(r, s, term)
    } else {
        EMPTY
    };
    lists::arguments(r, s, it, position, 0);
    intrinsics::any_intrinsic(&mut r.l, name, accessed, ty, ANY)
}

fn transmute<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    types: (Ty, Ty),
) -> (Datum, bool)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0 (Mir.intrinsic (Mir.transmute Mir.unit Mir.unit) []))
          result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if ty.form == Form::Memory {
        return lists::repeat(r, s, it, ty, position);
    }
    let name = Intrinsic::Transmute(types.0, types.1);
    (intrinsic(r, s, it, ty, position, name), false)
}

/// Only a `Load` row may leave a large value on loan, so this one is copied.
fn unaligned_load<level l>(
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
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0 (Mir.load (Mir.unaligned (Mir.deref gap Mir.unit))))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let pointer = listed(s, it.a);
    let from = values::address(r, s, pointer);
    let value = memory::load(&mut r.l, ty, from, NO_DOUBLES);
    if let Form::Memory = ty.form {
        return loans::copied(&mut r.l, value);
    }
    value
}

/// It hides nothing from this backend.
fn black_box<level l>(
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
    requires inside { IsFitting r.old s.old position it × (op_of it.op ≡ Code.other) }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0 (Mir.intrinsic (Mir.black_box Mir.unit) []))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if it.b != 1 {
        return WORD.at(r.l.decline());
    }
    let source = listed(s, it.a);
    let value = values::value(r, s, source);
    r.l.is_supported &= ty.form != Form::Memory;
    typed(&mut r.l, value, ty)
}

fn with_two_results<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    operator: WideOp,
    pair: Ty,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.assign 0
            (Mir.intrinsic (intrinsic_parts (intrinsic_of (Intrinsic_variants_.Wide operator pair))).left []))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(shape) = values::composite(r, s, it.ty) else {
        return WORD.at(r.l.decline());
    };
    let Some(places) = wide::places(s.layouts().known_shape(shape)) else {
        return WORD.at(r.l.decline());
    };
    let sign = wide::first_sign(s.layouts(), shape);
    lists::arguments(r, s, it, position, 0);
    wide::pair(&mut r.l, operator, ty, places, sign)
}

fn call<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    callee: FunctionRef<'_>,
) -> (Datum, bool)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside {
        IsFitting r.old s.old position it
        × (has_list (op_of it.op) ≡ true)
        × (calls_by_operand (function_ref_of callee) ≡ true → 0 < it.b)
    }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.call 0 (callee_parts (function_ref_of callee)).left [])
          result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let descriptor = match callee {
        FunctionRef::Indirect(_) => first_word(r, s, it).at,
        FunctionRef::Method(GenericArg::FromTable(_), _, index, more) if more.len() == 0 => {
            let table = first_word(r, s, it).at;
            lookups::method(&mut r.l, table, index)
        }
        FunctionRef::Method(GenericArg::TablePart(_, part), _, index, more) if more.len() == 0 => {
            let whole = first_word(r, s, it).at;
            lookups::method_of_part(&mut r.l, whole, part, index)
        }
        FunctionRef::IndirectC(_) => return call_code(r, s, it, ty, position),
        _ => return (WORD.at(r.l.decline()), false),
    };
    lists::arguments(r, s, it, position, 1);
    let room = lists::room_for_result(r, s, ty, position);
    let doubles = values::doubles(r, it.ty);
    let value = calls::call(
        &mut r.l,
        Callee::Descriptor(descriptor),
        ty,
        by_size(ty),
        room,
        doubles,
    );
    (value, room != ANY)
}

fn call_code<level l>(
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
    requires inside {
        IsFitting r.old s.old position it × (has_list (op_of it.op) ≡ true) × (0 < it.b)
    }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (Mir.call 0 (Mir.indirect_c gap) [])
          result.0 result.1
    }
    ensures exists { GoesOnTo r.old r.new result.0 }
    ensures same { MayPass r.old s.old r.new s.new position (IsTrue result.1) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let code = first_word(r, s, it).at;
    lists::arguments(r, s, it, position, 1);
    let room = lists::room_for_result(r, s, ty, position);
    let value = calls::call(
        &mut r.l,
        Callee::Code(code),
        ty,
        returning(ty),
        room,
        NO_DOUBLES,
    );
    (value, room != ANY)
}

fn first_scalar<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it }
    ensures reads { ReadsFirst (both r.old s.old) (both r.new s.new) it result }
    ensures is_scalar { IsTrue r.new.l.is_supported → IsTrue (is_scalar result.ty.form) }
    ensures exists { GoesOn r.old r.new × ScalarExists r.new.l result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let source = listed(s, it.a);
    values::scalar(r, s, source)
}

fn first_word<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it }
    ensures reads { ReadsFirst (both r.old s.old) (both r.new s.new) it result }
    ensures is_word { IsTrue r.new.l.is_supported → IsWordType result.ty }
    ensures exists { GoesOn r.old r.new × ScalarExists r.new.l result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let source = listed(s, it.a);
    values::word(r, s, source)
}
