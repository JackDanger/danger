// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The intrinsics.

ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    ArgumentsExist, DatumExists, IsBacked, SpendsExisting, StaysListedWith, ValuesExist
};
ghost {
  from Rattle.flat.specs.Internal.Operating use
    ComparesArguments, Exposes, FusesArguments, RepeatsArgument, TransfersArguments, is_repeat
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Actions use
    TakesOperands, WritesAction, WritesAnyAction, WritesPlainAction
};
ghost { from Rattle.flat.specs.Internal.Operating.Intrinsics use WritesIntrinsic, accessed_by };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.mir.specs.Meaning use name_of };
ghost { from Rattle.mir.types use operator-Intrinsic as Intrinsic_variants_ };
ghost { from Rattle.x64_backend.specs.SystemCalls use system_call_id };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, Form, Lowerer, ORDERING, Type, WORD, memory, parts};
use crate::fold::{arithmetic, bytes, selects};
use crate::scalars::{floats, retrying};
use crate::{calls, fold, scalars};
use base::ItemId;
use flat_ir::*;
use mir::{BinaryOp, BulkOp, Intrinsic, Mode, Ordering, Ty};
use object::{Runtime, Symbol};

/// The type of the value that an atomic operation accesses.
pub fn accessed_type(intrinsic: &Intrinsic<'_>) -> Option<Ty>
    ensures { result ≡ accessed_by intrinsic.now }
{
    match intrinsic {
        Intrinsic::AtomicLoad(_, ty)
        | Intrinsic::AtomicStore(_, ty)
        | Intrinsic::Swap(_, ty)
        | Intrinsic::CompareExchange(_, ty)
        | Intrinsic::Fetch(_, _, ty) => Some(*ty),
        _ => None,
    }
}

/// Takes the `arguments`. An atomic operation is on a value of the type `accessed`.
pub fn any_intrinsic<level l>(
    l: &mut Lowerer,
    intrinsic: Intrinsic<'_>,
    accessed: Type,
    ty: Type,
    room: Value,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ArgumentsExist l.old × IsType ty × ValueExists l.old.b room }
    requires sized { IsType accessed }
    ensures repeats {
        IsTrue (is_repeat intrinsic) → RepeatsArgument l.old l.new ty room result
    }
    ensures acts {
        is_repeat intrinsic ≡ false
        → WritesIntrinsic l.old l.new intrinsic accessed result ty
    }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Intrinsic::Repeat(_) = intrinsic {
        return repeat_argument(l, ty, room);
    }
    if let Intrinsic::Transmute(from, to) = intrinsic {
        return transmute(l, from, to, accessed, ty);
    }
    if ty == TWO_WORDS {
        return WORD.at(l.decline());
    }
    let (values, count) = operands(l);
    let word = act(l, intrinsic, accessed, values, count);
    ty.at(if ty.is_scalar() {
        scalars::from_word(l, ty, word)
    } else {
        NONE
    })
}

/// As many copies of the only argument as the type holds.
pub fn repeat_argument<level l>(l: &mut Lowerer, ty: Type, room: Value) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old × IsType ty × ValueExists l.old.b room }
    ensures repeats { RepeatsArgument l.old l.new ty room result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if l.arguments.len() != 1 {
        return WORD.at(l.decline());
    }
    let element = l.arguments.item(0).0;
    l.arguments.clear();
    parts::repeat(l, ty, element, room)
}

/// To a value that isn't kept in memory.
fn transmute<level l>(l: &mut Lowerer, from: Ty, to: Ty, accessed: Type, ty: Type) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old × IsType ty }
    ensures acts { WritesIntrinsic l.old l.new (Intrinsic_variants_.Transmute from to) accessed result ty }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if l.arguments.len() != 1 || ty.form == Form::Memory {
        return WORD.at(l.decline());
    }
    let whole = l.arguments.item(0).0;
    l.arguments.clear();
    parts::reread(l, whole, ty)
}

/// Takes the `arguments` of a copy or a fill.
pub fn bulk_arguments<level l>(l: &mut Lowerer, op: BulkOp)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old }
    ensures meaning { TransfersArguments l.old l.new op }
    ensures exists { SpendsExisting l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if l.arguments.len() != 3 {
        l.is_supported = false;
        return;
    }
    let (to, from, count) = (
        l.arguments.item(0).0,
        l.arguments.item(1).0,
        l.arguments.item(2).0,
    );
    l.arguments.clear();
    if !to.ty.is_word() || !count.ty.is_word() {
        l.is_supported = false;
        return;
    }
    match op {
        BulkOp::CopyNonoverlapping if from.ty.is_word() => {
            memory::copy(l, to.at, from.at, count.at);
        }
        BulkOp::CopyBytes if from.ty.is_word() => memory::copy_over(l, to.at, from.at, count.at),
        BulkOp::FillBytes if from.ty.is_byte() => memory::fill(l, to.at, from.at, count.at),
        _ => l.is_supported = false,
    }
}

/// Takes the `arguments` of a comparison of bytes.
pub fn compare_arguments<level l>(l: &mut Lowerer) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old }
    ensures meaning { ComparesArguments l.old l.new result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if l.arguments.len() != 3 {
        return WORD.at(l.decline());
    }
    let (left, right, count) = (
        l.arguments.item(0).0,
        l.arguments.item(1).0,
        l.arguments.item(2).0,
    );
    l.arguments.clear();
    if !left.ty.is_word() || !right.ty.is_word() || !count.ty.is_word() {
        return WORD.at(l.decline());
    }
    let routine = Symbol::Runtime(Runtime::Compare);
    ORDERING.at(calls::routine(l, routine, &[left.at, right.at, count.at], 0))
}

/// Takes the `arguments` of a fused multiply and add.
pub fn mul_add_arguments<level l>(l: &mut Lowerer, ty: Type) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old × IsType ty }
    ensures meaning { FusesArguments l.old l.new ty result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if l.arguments.len() != 3 {
        return WORD.at(l.decline());
    }
    let (left, right, addend) = (
        l.arguments.item(0).0,
        l.arguments.item(1).0,
        l.arguments.item(2).0,
    );
    l.arguments.clear();
    if !ty.is_float() || left.ty != ty || right.ty != ty || addend.ty != ty {
        return WORD.at(l.decline());
    }
    ty.at(floats::mul_add(l, ty, left.at, right.at, addend.at))
}

/// Keeps what the pointer reaches in memory, and gives the other value.
pub fn expose<level l>(l: &mut Lowerer, pointer: Value, value: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b pointer × ValueExists l.old.b value }
    ensures same { result ≡ value }
    ensures exposes { Exposes l.old l.new pointer }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    l.b.push(op(Kind::Expose, 8, 0, 8, pointer, ANY));
    value
}

/// Takes the `arguments`, and gives a word for each and their count.
fn operands<level l>(l: &mut Lowerer) -> ([Value; 6], u32)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old }
    ensures meaning { TakesOperands l.old l.new result.0 result.1 }
    ensures exists { SpendsExisting l.old l.new × ValuesExist l.new result.0 }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (mut values, count) = ([ANY; 6], l.arguments.len());
    for index in 0..count {
        let operand = l.arguments.item(index).0;
        if !operand.ty.is_scalar() || index >= 6 {
            l.is_supported = false;
            return (values, count);
        }
        values[index as usize] = bytes::to_word(&mut l.b, operand.at, operand.ty.width());
    }
    l.arguments.clear();
    (values, count)
}

/// Gives a word with the result's bits at the bottom.
fn act<level l>(
    l: &mut Lowerer,
    intrinsic: Intrinsic<'_>,
    accessed: Type,
    values: [Value; 6],
    count: u32,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValuesExist l.old values }
    requires sized { IsType accessed }
    ensures meaning { WritesAnyAction l.old l.new values count intrinsic accessed result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match retrying::operator(&intrinsic) {
        Some(operator) => retrying::fetch(l, operator, accessed, values),
        None => on_words(l, intrinsic, accessed, values, count),
    }
}

/// The same, for those that take MIR one step.
fn on_words<level l>(
    l: &mut Lowerer,
    intrinsic: Intrinsic<'_>,
    accessed: Type,
    values: [Value; 6],
    count: u32,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValuesExist l.old values }
    requires sized { IsType accessed }
    ensures meaning { WritesAction l.old l.new values count intrinsic accessed result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match intrinsic {
        Intrinsic::Addr => values[0],
        Intrinsic::ExposeProvenance => expose(l, values[0], values[0]),
        Intrinsic::WithExposedProvenance => {
            l.b.push(marker(Kind::Barrier, 0, 0));
            values[0]
        }
        Intrinsic::WithAddr => expose(l, values[0], values[1]),
        Intrinsic::Prefetch => ANY,
        Intrinsic::SpinLoop => {
            l.b.push(marker(Kind::Barrier, PAUSES, 0));
            ANY
        }
        Intrinsic::Offset => arithmetic::alu(&mut l.b, ADD, 8, values[0], values[1]),
        Intrinsic::Distance => arithmetic::alu(&mut l.b, SUB, 8, values[0], values[1]),
        Intrinsic::Select(_) => selects::choose(&mut l.b, values[0], values[1], values[2]),

        Intrinsic::AtomicLoad(..)
        | Intrinsic::AtomicStore(..)
        | Intrinsic::Swap(..)
        | Intrinsic::Fetch(..)
        | Intrinsic::CompareExchange(..) => atomic(l, intrinsic, accessed, values),
        other => by_routine(l, other, values, count),
    }
}

fn atomic<level l>(
    l: &mut Lowerer,
    intrinsic: Intrinsic<'_>,
    accessed: Type,
    values: [Value; 6],
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValuesExist l.old values }
    requires sized { IsType accessed }
    ensures meaning {
        (count : ℕ) → WritesAction l.old l.new values count intrinsic accessed result
    }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let which = match intrinsic {
        Intrinsic::AtomicLoad(..) => ATOMIC_LOAD,
        Intrinsic::AtomicStore(Ordering::AcquireRelease, _) => ATOMIC_STORE,
        Intrinsic::AtomicStore(Ordering::SeqCst, _) => SWAP,
        Intrinsic::Swap(..) => SWAP,
        Intrinsic::Fetch(BinaryOp::Add(Mode::Wrapping), ..) => FETCH_ADD,
        Intrinsic::CompareExchange(..) => COMPARE_SWAP,
        _ => return l.decline(),
    };
    if !accessed.is_scalar() {
        return l.decline();
    }
    l.b.push(Op {
        c: values[2],
        ..op(
            Kind::Atomic,
            accessed.width(),
            which,
            8,
            values[0],
            values[1],
        )
    })
}

fn by_routine<level l>(
    l: &mut Lowerer,
    intrinsic: Intrinsic<'_>,
    values: [Value; 6],
    count: u32,
) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValuesExist l.old values }
    ensures meaning { WritesPlainAction l.old l.new values count intrinsic result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let routine = match intrinsic {
        Intrinsic::MapPages => Runtime::MapPages,
        Intrinsic::UnmapPages => Runtime::UnmapPages,
        Intrinsic::RemapPages => Runtime::RemapPages,
        Intrinsic::Spawn => Runtime::Spawn,
        Intrinsic::Wake => return wake(l, values, count),
        Intrinsic::Wait => return wait(l, values, count),
        Intrinsic::SystemCall(ref call) => match routine_id(call.name()) {
            Some(id) => Runtime::SystemCall(id),
            None => return l.decline(),
        },
        _ => return l.decline(),
    };
    calls::routine(l, Symbol::Runtime(routine), &values, 0)
}

fn wake<level l>(l: &mut Lowerer, mut values: [Value; 6], count: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValuesExist l.old values }
    ensures meaning { WritesPlainAction l.old l.new values count Intrinsic_variants_.Wake result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if count == 1 {
        values[1] = fold::constant(&mut l.b, u32::MAX as u64);
    }
    calls::routine(l, Symbol::Runtime(Runtime::Wake), &values, 0)
}

fn wait<level l>(l: &mut Lowerer, mut values: [Value; 6], count: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValuesExist l.old values }
    ensures meaning { WritesPlainAction l.old l.new values count Intrinsic_variants_.Wait result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    values[3] = values[2];
    values[2] = fold::constant(&mut l.b, (count == 3) as u64);
    calls::routine(l, Symbol::Runtime(Runtime::Wait), &values, 0)
}

fn routine_id(name: &[u8]) -> Option<ItemId>
    ensures { IfSome result λ id. id ≡ system_call_id (name_of name.now) }
{
    let Ok(text) = std::str::from_utf8(name) else {
        return None;
    };
    Some(ItemId::root(text))
}
