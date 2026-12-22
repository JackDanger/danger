// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests, once for each function, that it has each term that it names and each operand that is read.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost {
  from Rattle.mir.specs.Meaning use
    function_ref_of, generic_arg_of, intrinsic_of, operand_of, place_of, rvalue_of, vector_op_of
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, ArgumentIn, CalleeIn, HasArity, HasItsTerms, IntrinsicIn, IsTyped, OperandIn, PlaceIn,
    RvalueIn, StatementIn, StepIn, VectorIn, terms_of
};
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::reads::operand_in;
use crate::walk::{Visitor, visit};
use mir::{
    Body, Function, FunctionRef, GenericArg, Intrinsic, List, Operand, Place, Projection, Rvalue,
    Statement, Ty, VectorOp,
};
use mir_library::has_terms_in_order;

pub fn has_its_terms(function: &Function<'_>) -> bool
    ensures { IsTrue result → HasItsTerms function.now }
{
    let count = count_terms(function);
    header_is_in(function, count) & are_terms_below(&function.body, count)
}

/// This tests all but the body.
pub fn header_is_in(function: &Function<'_>, count: u64) -> bool
    requires { count ≤ terms_of function.now }
    ensures { IsTrue result → IsTyped count (body_of function.now.body) → HasItsTerms function.now }
{
    has_terms_in_order(&function.generics)
        & are_in(function.parameters.clone(), count)
        & are_in(function.variables.clone(), count)
        & is_in(function.result, count)
}

pub fn count_terms(function: &Function<'_>) -> u64
    ensures { result ≤ terms_of function.now }
{
    let generics = &function.generics;
    (generics.parameter_count as u64).saturating_add(generics.terms.len() as u64)
}

/// Whether each term that the body names is below the count.
fn are_terms_below(body: &Body<'_>, count: u64) -> bool
    ensures { IsTrue result → IsTyped count (body_of body.now) }
{
    let mut named = Named {
        count,
        are_below: true,
    };
    visit(body.clone(), &mut named);
    named.are_below
}

#[derive(Clone, Copy)]
struct Named {
    count: u64,
    are_below: bool,
}

impl Visitor for Named {
    ghost visits = {
        record {
          worlds = record {
            World = ℕ;
            Fits = λ count it. (count ≡ it.count) × (it.are_below ≡ true);
          };
          Seen = StatementIn;
        }
    };

    fn statement(&mut self, statement: &Statement<'_>) {
        self.are_below &= statement_is_in(statement, self.count);
    }
}

pub fn statement_is_in(statement: &Statement<'_>, count: u64) -> bool
    ensures { IsTrue result → StatementIn count (statement_of statement.now) }
{
    match statement {
        Statement::Assign(_, rvalue) => rvalue_is_in(rvalue, count),
        Statement::Store(place, value) => place_is_in(place, count) & operand_is_in(*value, count),
        Statement::Vector(_, operation) => vector_is_in(operation, count),
        Statement::Bulk(_, _, operands) => operands_are_in(operands, count),
        Statement::Call(_, callee, operands) => {
            callee_is_in(callee, count) & operands_are_in(operands, count)
        }
        Statement::WithStorage(_, ty, _) => is_in(*ty, count),
        Statement::Cond(a, _, _) | Statement::Switch(a, _, _) | Statement::Return(a) => {
            operand_is_in(*a, count)
        }
        _ => true,
    }
}

fn vector_is_in(operation: &VectorOp<'_>, count: u64) -> bool
    ensures { IsTrue result → VectorIn count (vector_op_of operation.now) }
{
    match operation {
        VectorOp::EachLane(lane) | VectorOp::AllOnesIf(lane) => rvalue_is_in(lane, count),
        VectorOp::LaneIndices => true,
        VectorOp::ToBools(mask) => operand_is_in(operand_in(*mask), count),
        VectorOp::ToBitmask(a)
        | VectorOp::FromArray(a)
        | VectorOp::ToArray(a)
        | VectorOp::Reinterpret(a)
        | VectorOp::Sha256Schedule(a) => operand_is_in(*a, count),
        VectorOp::Fold(_, a, b)
        | VectorOp::GetLane(a, b)
        | VectorOp::Shuffle(a, b, _)
        | VectorOp::Swizzle(_, a, b)
        | VectorOp::Sha256Rounds(a, b) => operand_is_in(*a, count) & operand_is_in(*b, count),
        VectorOp::SetLane(a, b, c) | VectorOp::ShuffleBy(a, b, c) => {
            operand_is_in(*a, count) & operand_is_in(*b, count) & operand_is_in(*c, count)
        }
        VectorOp::Select(mask, a, b)
        | VectorOp::MaskedLoad(mask, a, b)
        | VectorOp::Gather(mask, a, b)
        | VectorOp::MaskedStore(mask, a, b)
        | VectorOp::Scatter(mask, a, b) => {
            operand_is_in(operand_in(*mask), count)
                & operand_is_in(*a, count)
                & operand_is_in(*b, count)
        }
    }
}

pub fn rvalue_is_in(rvalue: &Rvalue<'_>, count: u64) -> bool
    ensures { IsTrue result → RvalueIn count (rvalue_of rvalue.now) }
{
    match rvalue {
        Rvalue::Operand(a)
        | Rvalue::ChooseBits(_, a)
        | Rvalue::Extract(a, _, _)
        | Rvalue::VariantOf(a) => operand_is_in(*a, count),
        Rvalue::Unary(_, ty, a) => is_in(*ty, count) & operand_is_in(*a, count),
        Rvalue::Binary(_, ty, a, b) => {
            is_in(*ty, count) & operand_is_in(*a, count) & operand_is_in(*b, count)
        }
        Rvalue::MulAdd(_, ty, a, b, c) => {
            is_in(*ty, count)
                & operand_is_in(*a, count)
                & operand_is_in(*b, count)
                & operand_is_in(*c, count)
        }
        Rvalue::Cast(from, to, a)
        | Rvalue::TruncatingCast(from, to, a)
        | Rvalue::SaturatingCast(from, to, a)
        | Rvalue::BitCast(from, to, a)
        | Rvalue::RoundingCast(_, from, to, a) => {
            is_in(*from, count) & is_in(*to, count) & operand_is_in(*a, count)
        }
        Rvalue::Construct(ty, _, fields) => is_in(*ty, count) & operands_are_in(fields, count),
        Rvalue::Load(place) | Rvalue::AddressOf(place) | Rvalue::VariantAt(place) => {
            place_is_in(place, count)
        }
        Rvalue::SizeOf(ty) | Rvalue::AlignOf(ty) => is_in(*ty, count),
        Rvalue::SizeFrom(a) | Rvalue::AlignFrom(a) => argument_is_in(*a, count),
        Rvalue::ConstValue(term) | Rvalue::TablePointer(term) => (*term as u64) < count,
        Rvalue::IsSame(a, b) => argument_is_in(*a, count) & argument_is_in(*b, count),
        Rvalue::FunctionPointer(callee) => callee_is_in(callee, count),
        Rvalue::Intrinsic(it, operands) => {
            intrinsic_is_in(it, count) & operands_are_in(operands, count) & has_arity(it, operands)
        }
        _ => true,
    }
}

fn intrinsic_is_in(intrinsic: &Intrinsic<'_>, count: u64) -> bool
    ensures { IsTrue result → IntrinsicIn count (intrinsic_of intrinsic.now) }
{
    match intrinsic {
        Intrinsic::Wide(_, ty)
        | Intrinsic::Select(ty)
        | Intrinsic::Repeat(ty)
        | Intrinsic::BlackBox(ty)
        | Intrinsic::AtomicLoad(_, ty)
        | Intrinsic::AtomicStore(_, ty)
        | Intrinsic::Swap(_, ty)
        | Intrinsic::CompareExchange(_, ty)
        | Intrinsic::Fetch(_, _, ty) => is_in(*ty, count),
        Intrinsic::Transmute(from, to) => is_in(*from, count) & is_in(*to, count),
        _ => true,
    }
}

fn has_arity(intrinsic: &Intrinsic<'_>, operands: &List<'_, Operand>) -> bool
    ensures {
        IsTrue result → HasArity (intrinsic_of intrinsic.now) (length (map operand_of operands.now))
    }
{
    match intrinsic {
        Intrinsic::Addr => operands.len() == 1,
        Intrinsic::WithAddr => operands.len() == 2,
        _ => true,
    }
}

pub fn callee_is_in(callee: &FunctionRef<'_>, count: u64) -> bool
    ensures { IsTrue result → CalleeIn count (function_ref_of callee.now) }
{
    match callee {
        FunctionRef::Function(_, arguments) => arguments_are_in(arguments, count),
        FunctionRef::Method(witness, _, _, arguments) => {
            argument_is_in(*witness, count) & arguments_are_in(arguments, count)
        }
        FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => {
            operand_is_in(*pointer, count)
        }
    }
}

fn arguments_are_in(arguments: &List<'_, GenericArg>, count: u64) -> bool
    ensures { IsTrue result → All (ArgumentIn count) (map generic_arg_of arguments.now) }
{
    let mut rest = arguments.clone();
    while let Some(argument) = rest.next() {
        if !argument_is_in(argument, count) {
            return false;
        }
    }
    true
}

fn argument_is_in(argument: GenericArg, count: u64) -> bool
    ensures { IsTrue result → ArgumentIn count (generic_arg_of argument) }
{
    match argument {
        GenericArg::Known(term) => (term as u64) < count,
        GenericArg::FromTable(table) | GenericArg::TablePart(table, _) => {
            operand_is_in(table, count)
        }
    }
}

fn place_is_in(place: &Place<'_>, count: u64) -> bool
    ensures { IsTrue result → PlaceIn count (place_of place.now) }
{
    operand_is_in(place.pointer, count)
        & is_in(place.ty, count)
        & steps_are_in(&place.projections, count)
}

fn steps_are_in(steps: &List<'_, Projection>, count: u64) -> bool
    ensures { IsTrue result → All (StepIn count) steps.now }
{
    let mut rest = steps.clone();
    while let Some(step) = rest.next() {
        if !step_is_in(step, count) {
            return false;
        }
    }
    true
}

#[inline]
fn step_is_in(step: Projection, count: u64) -> bool
    ensures { IsTrue result → StepIn count step }
{
    match step {
        Projection::Element(a) | Projection::Further(a) => operand_is_in(a, count),
        _ => true,
    }
}

fn operands_are_in(operands: &List<'_, Operand>, count: u64) -> bool
    ensures { IsTrue result → All (OperandIn count) (map operand_of operands.now) }
{
    let mut rest = operands.clone();
    while let Some(operand) = rest.next() {
        if !operand_is_in(operand, count) {
            return false;
        }
    }
    true
}

#[inline]
fn operand_is_in(operand: Operand, count: u64) -> bool
    ensures { IsTrue result → OperandIn count (operand_of operand) }
{
    match operand {
        Operand::Copy(_) => true,
        Operand::Constant(ty, _) => is_in(ty, count),
        Operand::WideConstant(ty, _) => is_in(ty, count),
    }
}

fn are_in(mut tys: List<'_, Ty>, count: u64) -> bool
    ensures { IsTrue result → AreTyped count tys }
{
    while let Some(ty) = tys.next() {
        if !is_in(ty, count) {
            return false;
        }
    }
    true
}

#[inline]
fn is_in(ty: Ty, count: u64) -> bool
    ensures { IsTrue result → IsTypeBelow count ty }
{
    match ty {
        Ty::Term(term) => (term as u64) < count,
        _ => true,
    }
}
