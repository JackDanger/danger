// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statements on vectors.

ghost { from Rattle.flat.specs.Internal.Code.Entries use GoesOn, GoesOnTo, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Code.Handle use IsKept };
ghost { from Rattle.flat.specs.Internal.Code.Others use CopiesAs };
ghost { from Rattle.flat.specs.Internal.Code.Reading use both, is_pair, is_vector };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    CanRead, FirstExists, GivesValue, IsFitting, KeepsValues, NamesType, OperandExists, SameText,
    TablesFit
};
ghost {
  from Rattle.flat.specs.Internal.Code.Vectors use
    Does, FitsWork, HasLanes, IsFullAt, IsHomeFor, IsOneAt, IsTypeOf, ListsLanes, Looks, Makes,
    form_of
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating.Lanes use IsInteger, IsSize };
ghost { from Rattle.flat.specs.Internal.Operating.Listed use HasWork };
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use IsPairHome, vector_home };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, IsType };
ghost { from Rattle.flat.types use lanes-Work as Work };
ghost { from Rattle.mir.specs.Meaning use vector_op_of };
ghost { from Rattle.specializer.types use code-Op as Op };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::halves::{FOUR_WORDS, PAIR, QUAD, keeps_vectors, kept_in};
use crate::data::several::FOUR_VECTORS;
use crate::data::vectors::{HOME, TWO_WORDS, suits};
use crate::data::{Datum, Form, Type, WORD};
use crate::from_code::compute::typed;
use crate::from_code::{Reader, listed, lists, ops, others, values};
use crate::lanes;
use crate::lanes::Work;
use crate::lanes::listed::on_arguments;
use crate::lanes::tasks::are_alike;
use mir::{FunctionRef, Rvalue, Statement, Ty, VectorOp};
use specializer::Written;
use specializer::code::{CONSTANT, Instruction, Op};
use specializer::terms::{SCALAR_COUNT, TermId};

/// The terms of the two types of such floats are this one and the one two before it.
const DOUBLES: TermId = SCALAR_COUNT - 1;

/// The first of these that the code has.
#[derive(Clone, Copy)]
pub enum Ahead {
    Nothing,
    Lanes,
    /// Only MIR's reader gives a function a table.
    Table,
}

/// Also says whether some value may be a float of eight bytes. If none is, words are only moved.
pub fn look_ahead(r: &Reader, s: &Written<'_, '_>) -> (Ahead, bool)
    requires { CanRead r.now s.now }
{
    let (mut position, mut wanted) = (0, DOUBLES);
    loop {
        position = next_notable(r, s, position, wanted);
        if position >= r.code.instructions.len {
            return (Ahead::Nothing, wanted != DOUBLES);
        }
        let it = r.at(s, position);
        if it.ty | 2 == DOUBLES {
            wanted = 0;
        }
        if let Op::Other = it.op {
            let found = ahead_of(&others::stored(s, it.c));
            if !matches!(found, Ahead::Nothing) {
                return (found, true);
            }
        }
        position += 1;
    }
}

/// The next `Other` or value of a wanted type, or else the end.
fn next_notable(r: &Reader, s: &Written<'_, '_>, first: u32, wanted: TermId) -> u32
    requires { CanRead r.now s.now }
{
    for position in first..r.code.instructions.len {
        let it = r.at(s, position);
        if matches!(it.op, Op::Other) || it.ty | 2 == wanted {
            return position;
        }
    }
    r.code.instructions.len
}

fn ahead_of(statement: &Statement<'_>) -> Ahead {
    match statement {
        Statement::Vector(..) => Ahead::Lanes,
        Statement::Assign(_, Rvalue::TablePointer(_)) => Ahead::Table,
        Statement::Assign(_, Rvalue::FunctionPointer(FunctionRef::Function(_, arguments)))
            if arguments.len() > 0 => Ahead::Table,
        _ => Ahead::Nothing,
    }
}

/// Whether a value of this type is best moved as a vector.
#[inline(always)]
pub fn is_whole<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId, ty: Type) -> bool
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning { Looks (both r.old s.old) (both r.new s.new) λ _. Unit }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if !r.l.has_lanes || ty.form != Form::Words {
        return false;
    }
    match values::laid_out(s, term) {
        Some(shape) => suits(s.layouts(), shape, ty.size),
        None => false,
    }
}

/// The type of the variable that keeps values of this type.
#[inline(always)]
pub fn home_for<level l>(r: &Reader, s: &mut Written<'_, '_>, term: TermId, ty: Type) -> Type
where
    l >= 1,
    logic l
    requires { IsType ty × CanRead r.now s.old × NamesType r.now s.old term }
    ensures meaning { IsKept s.old s.new × IsHomeFor ty result }
    ensures exists { IsType result }
    ensures same { SameText s.old s.new }
{
    if !r.l.has_lanes || ty.form != Form::Words {
        return ty;
    }
    match values::laid_out(s, term) {
        Some(shape) if suits(s.layouts(), shape, ty.size) => whole_home(ty),
        _ => ty,
    }
}

#[inline(always)]
#[total]
fn whole_home(ty: Type) -> Type
    requires { IsType ty }
    ensures meaning { IsHomeFor ty result }
    ensures exists { IsType result }
{
    if ty == TWO_WORDS {
        HOME
    } else if ty == FOUR_WORDS {
        PAIR
    } else if ty == FOUR_VECTORS {
        QUAD
    } else {
        ty
    }
}

#[inline(always)]
pub fn is_pair<level l>(r: &mut Reader, s: &mut Written<'_, '_>, number: u32, held: Datum) -> bool
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × (number < r.old.code.variables.len) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. result ≡ is_pair source number held
    }
    ensures size { IsTrue result → IsPairHome held.ty }
    ensures variables { r.new.own.variables ≡ r.old.own.variables }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if !keeps_vectors(held.ty) {
        return false;
    }
    let term = values::variable_type(r, s, number);
    values::ty(r, s, term).size == kept_in(held.ty).size
}

#[inline(always)]
pub fn is_vector<level l>(r: &mut Reader, s: &mut Written<'_, '_>, number: u32, held: Datum) -> bool
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × (number < r.old.code.variables.len) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. result ≡ is_vector source number held
    }
    ensures size { IsTrue result → held.ty ≡ vector_home }
    ensures variables { r.new.own.variables ≡ r.old.own.variables }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if held.ty != HOME {
        return false;
    }
    let term = values::variable_type(r, s, number);
    values::ty(r, s, term).size == TWO_WORDS.size
}

pub fn operation<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    op: VectorOp<'_>,
    bytes: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty × IsSize bytes }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    requires listed { HasWork (vector_op_of op) Work.Moves → 0 < it.b }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (form_of (vector_op_of op))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let work = lanes::work_of(&op);
    let value = any_work(r, s, it, position, work, bytes);
    typed(&mut r.l, value, ty)
}

fn any_work<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    work: Work,
    bytes: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsSize bytes }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    requires listed { work ≡ Work.Moves → 0 < it.b }
    ensures meaning { Does (both r.old s.old) (both r.new s.new) it position work result }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match work {
        Work::Moves => moved(r, s, it, position),
        _ => worked(r, s, it, position, work, bytes),
    }
}

fn moved<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × FirstExists r.old s.old it }
    ensures meaning { Does (both r.old s.old) (both r.new s.new) it position Work.Moves result }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let source = listed(s, it.a);
    let value = values::value(r, s, source);
    r.l.is_supported &= value.ty.form != Form::Memory;
    value
}

fn worked<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    work: Work,
    bytes: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsSize bytes }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    requires works { ¬ (work ≡ Work.Moves) }
    ensures meaning { Does (both r.old s.old) (both r.new s.new) it position work result }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (first, lane) = fit(r, s, it, position, work, bytes);
    lists::arguments(r, s, it, position, 0);
    on_arguments(&mut r.l, work, first, lane, bytes)
}

/// The types of the lanes of the first operand and of the others.
fn fit<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    work: Work,
    bytes: u32,
) -> (Type, Type)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        Looks
          (both r.old s.old)
          (both r.new s.new)
          λ source. FitsWork source bytes it work result.0 result.1
    }
    ensures exists { HasWidth result.0 × HasWidth result.1 × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let first = lane_at(r, s, it, position, 0, WORD, bytes);
    let lane = lane_at(r, s, it, position, 1, first, bytes);
    let last = lane_at(r, s, it, position, 2, lane, bytes);
    r.l.is_supported &= last == lane;
    check_result(r, s, it, position, work, first, lane, bytes);
    (first, lane)
}

fn check_result<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    work: Work,
    first: Type,
    lane: Type,
    bytes: u32,
)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. Makes source bytes it work first lane
    }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Work::TakesSigns = work {
        r.l.is_supported &= first == lane;
        return;
    }
    let made = lane_of(r, s, it.ty, bytes);
    r.l.is_supported &= are_alike(work, first, lane, made);
}

/// Of this operand, if the instruction has so many.
fn lane_at<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    index: u32,
    otherwise: Type,
    bytes: u32,
) -> Type
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × HasWidth otherwise }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source.
          (IsInteger otherwise → IsInteger result) × ListsLanes source bytes it index result
    }
    ensures exists { HasWidth result × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if index < it.b {
        let operand = listed(s, it.a + index);
        lane_in(r, s, operand, bytes)
    } else {
        otherwise
    }
}

/// Of a vector, or of an integer that stands for one.
fn lane_in<level l>(r: &mut Reader, s: &mut Written<'_, '_>, operand: u32, bytes: u32) -> Type
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old operand }
    requires named { operand < 2 ^ 31 → GivesValue r.old s.old operand }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. HasLanes source bytes operand result
    }
    ensures exists { HasWidth result × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let term = type_of(r, s, operand);
    if term < SCALAR_COUNT {
        integer(r, s, term)
    } else {
        lane_of(r, s, term, bytes)
    }
}

/// An address has the type of its place there, so it is declined.
pub fn type_of<level l>(r: &mut Reader, s: &Written<'_, '_>, operand: u32) -> TermId
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.now × OperandExists r.old s.now operand }
    requires named { operand < 2 ^ 31 → GivesValue r.old s.now operand }
    ensures meaning {
        Looks (both r.old s.now) (both r.new s.now) λ source. IsTypeOf source operand result
    }
    ensures named { NamesType r.new s.now result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.now r.new s.now }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if operand < CONSTANT {
        let row = r.at(s, operand);
        r.l.is_supported &= !ops::is_address(row.op);
        row.ty
    } else {
        s.store().constants.item(operand - CONSTANT).ty
    }
}

fn integer<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Type
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × (term < 20) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. IsOneAt source term result
    }
    ensures exists { HasWidth result × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let lane = values::ty(r, s, term);
    let written = specializer::terms::scalar(term).unwrap();
    if matches!(written, Ty::Int(_)) && lane.is_scalar() {
        return lane;
    }
    r.l.decline();
    WORD
}

fn lane_of<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId, bytes: u32) -> Type
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. IsFullAt source bytes term result
    }
    ensures exists { HasWidth result × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let shape = values::shape(r, s, term);
    lanes::lane_of(&mut r.l, s.layouts(), shape, bytes)
}
