// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that a statement reads.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost {
  from Rattle.mir.specs.Meaning use
    function_ref_of, generic_arg_of, mask_of, operand_of, place_of, rvalue_of, vector_op_of
};
ghost {
  from Rattle.mir_optimizer.specs.Promote.Reading use
    AddsReads, passed_by, read_by, step_operands, tables_for, tables_in
};
ghost {
  from RattleMirOptimizer.Promote.Reads use
    callee_operands, mask_operand, operands_of, place_operands, table_operands, vector_operands
};
ghost { from RattlePlans.Checks use mentioned };
ghost { from std.List use map };

use crate::table::Table;
use mir::{
    FunctionRef, GenericArg, List, Local, Mask, Operand, Place, Projection, Rvalue, Statement,
    VectorOp,
};

/// Like `add_reads`, with the local that the statement assigns.
pub fn add_mentions(statement: &Statement<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (mentioned (statement_of statement.now)) }
{
    add_reads(statement, locals);
    match statement {
        Statement::Assign(a, _)
        | Statement::Bulk(a, _, _)
        | Statement::Call(a, _, _)
        | Statement::WithStorage(a, _, _) => add(Operand::Copy(*a), locals),
        Statement::Vector(a, _) => add(Operand::Copy(*a), locals),
        _ => {}
    }
}

/// The tables among its generic arguments.
pub fn add_passed(statement: &Statement<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (passed_by (statement_of statement.now)) }
{
    match statement {
        Statement::Call(_, callee, _) => add_tables(callee, locals),
        Statement::Assign(_, Rvalue::FunctionPointer(callee)) => add_tables(callee, locals),
        _ => {}
    }
}

fn add_tables(callee: &FunctionRef<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (tables_for (function_ref_of callee.now)) }
{
    match callee {
        FunctionRef::Function(_, arguments) => add_arguments(arguments.clone(), locals),
        FunctionRef::Method(_, _, _, arguments) => add_arguments(arguments.clone(), locals),
        _ => {}
    }
}

fn add_arguments(mut arguments: List<'_, GenericArg>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (tables_in (map generic_arg_of arguments)) }
{
    while let Some(argument) = arguments.next() {
        add_argument(argument, locals);
    }
}

/// Leaves out the statements inside it.
pub fn add_reads(statement: &Statement<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (read_by (statement_of statement.now)) }
{
    match statement {
        Statement::Assign(_, rvalue) => add_rvalue(rvalue, locals),
        Statement::Store(place, value) => {
            add_place(place, locals);
            add(*value, locals);
        }
        Statement::Vector(_, operation) => add_vector(operation, locals),
        Statement::Bulk(_, _, operands) => add_all(operands, locals),
        Statement::Call(_, callee, operands) => {
            add_callee(callee, locals);
            add_all(operands, locals);
        }
        Statement::Cond(a, _, _) | Statement::Switch(a, _, _) | Statement::Return(a) => {
            add(*a, locals)
        }
        _ => {}
    }
}

pub fn add_rvalue(rvalue: &Rvalue<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (operands_of (rvalue_of rvalue.now)) }
{
    match rvalue {
        Rvalue::Operand(a)
        | Rvalue::Unary(_, _, a)
        | Rvalue::Cast(_, _, a)
        | Rvalue::TruncatingCast(_, _, a)
        | Rvalue::SaturatingCast(_, _, a)
        | Rvalue::BitCast(_, _, a)
        | Rvalue::RoundingCast(_, _, _, a)
        | Rvalue::ChooseBits(_, a)
        | Rvalue::Extract(a, _, _)
        | Rvalue::VariantOf(a) => add(*a, locals),
        Rvalue::Binary(_, _, a, b) => {
            add(*a, locals);
            add(*b, locals);
        }
        Rvalue::MulAdd(_, _, a, b, c) => {
            add(*a, locals);
            add(*b, locals);
            add(*c, locals);
        }
        Rvalue::Construct(_, _, operands) | Rvalue::Intrinsic(_, operands) => {
            add_all(operands, locals)
        }
        Rvalue::Load(place) | Rvalue::AddressOf(place) | Rvalue::VariantAt(place) => {
            add_place(place, locals)
        }
        Rvalue::SizeFrom(a) | Rvalue::AlignFrom(a) => add_argument(*a, locals),
        Rvalue::IsSame(a, b) => {
            add_argument(*a, locals);
            add_argument(*b, locals);
        }
        Rvalue::FunctionPointer(callee) => add_callee(callee, locals),
        Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_)
        | Rvalue::ConstValue(_)
        | Rvalue::CFunctionPointer(_)
        | Rvalue::TablePointer(_)
        | Rvalue::StaticPointer(_)
        | Rvalue::ThreadLocalPointer(_) => {}
    }
}

fn add_vector(operation: &VectorOp<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (vector_operands (vector_op_of operation.now)) }
{
    match operation {
        VectorOp::EachLane(lane) | VectorOp::AllOnesIf(lane) => add_rvalue(lane, locals),
        VectorOp::LaneIndices => {}
        VectorOp::ToBools(mask) => add(operand_in(*mask), locals),
        VectorOp::ToBitmask(a)
        | VectorOp::FromArray(a)
        | VectorOp::ToArray(a)
        | VectorOp::Reinterpret(a)
        | VectorOp::Sha256Schedule(a) => add(*a, locals),
        VectorOp::Fold(_, a, b)
        | VectorOp::GetLane(a, b)
        | VectorOp::Shuffle(a, b, _)
        | VectorOp::Swizzle(_, a, b)
        | VectorOp::Sha256Rounds(a, b) => {
            add(*a, locals);
            add(*b, locals);
        }
        VectorOp::SetLane(a, b, c) | VectorOp::ShuffleBy(a, b, c) => add_three(*a, *b, *c, locals),
        VectorOp::Select(mask, a, b)
        | VectorOp::MaskedLoad(mask, a, b)
        | VectorOp::Gather(mask, a, b)
        | VectorOp::MaskedStore(mask, a, b)
        | VectorOp::Scatter(mask, a, b) => add_three(operand_in(*mask), *a, *b, locals),
    }
}

fn add_three(a: Operand, b: Operand, c: Operand, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new [ operand_of a, operand_of b, operand_of c ] }
{
    add(a, locals);
    add(b, locals);
    add(c, locals);
}

pub fn operand_in(mask: Mask) -> Operand
    ensures { operand_of result ≡ mask_operand (mask_of mask) }
{
    match mask {
        Mask::TrueLanes(a) | Mask::TopBits(a) | Mask::SetBits(a) | Mask::FirstLanes(a) => a,
    }
}

/// Passing a table as a generic argument faults, so only a method's witness can read one.
pub fn add_callee(callee: &FunctionRef<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (callee_operands (function_ref_of callee.now)) }
{
    match callee {
        FunctionRef::Function(..) => {}
        FunctionRef::Method(witness, _, _, _) => add_argument(*witness, locals),
        FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => add(*pointer, locals),
    }
}

fn add_argument(argument: GenericArg, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (table_operands (generic_arg_of argument)) }
{
    match argument {
        GenericArg::Known(_) => {}
        GenericArg::FromTable(table) | GenericArg::TablePart(table, _) => add(table, locals),
    }
}

pub fn add_place(place: &Place<'_>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (place_operands (place_of place.now)) }
{
    add(place.pointer, locals);
    let mut steps = place.projections.clone();
    while let Some(step) = steps.next() {
        add_step(step, locals);
    }
}

pub fn add_all(operands: &List<'_, Operand>, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (map operand_of operands.now) }
{
    let mut rest = operands.clone();
    while let Some(operand) = rest.next() {
        add(operand, locals);
    }
}

#[inline]
fn add(operand: Operand, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new [ operand_of operand ] }
{
    if let Operand::Copy(local) = operand {
        locals.push(local);
    }
}

#[inline]
fn add_step(step: Projection, locals: &mut Table<Local>)
    ensures { AddsReads locals.old locals.new (step_operands step) }
{
    match step {
        Projection::Element(a) | Projection::Further(a) => add(a, locals),
        _ => {}
    }
}
