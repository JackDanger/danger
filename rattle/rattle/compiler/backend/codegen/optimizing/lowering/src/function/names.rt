// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many locals a function needs for a statement to name only its own. MIR checks this as it
//! runs, so a valid function may have a statement that names another.

ghost { from Prim.Native.Nat use suc };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    greatest, named_by, named_by_argument, named_by_callee, named_by_leaf, named_by_place,
    named_by_rvalue, named_by_step
};

use super::inputs;
use mir::{FunctionRef, GenericArg, List, Local, Operand, Place, Projection, Rvalue, Statement};

/// A count of locals, or the number of a local's register. There are fewer than registers.
pub(crate) fn as_local(number: usize) -> Local
    requires { number < 2 ^ 32 }
    ensures { result ≡ number }
{
    number as Local
}

pub(crate) fn named_by_local(local: Local) -> u64
    ensures { result ≡ suc local }
{
    local as u64 + 1
}

pub(crate) fn named_by(operand: Operand) -> u64
    ensures { result ≡ named_by operand }
{
    match operand {
        Operand::Copy(local) => named_by_local(local),
        _ => 0,
    }
}

fn named_by_all(mut operands: List<'_, Operand>) -> u64
    ensures { result ≡ greatest named_by operands }
{
    let mut most: u64 = 0;
    while let Some(next) = operands.next() {
        most = most.max(named_by(next));
    }
    most
}

fn named_by_step(step: Projection) -> u64
    ensures { result ≡ named_by_step step }
{
    match step {
        Projection::Element(count) | Projection::Further(count) => named_by(count),
        _ => 0,
    }
}

fn named_by_steps(mut steps: List<'_, Projection>) -> u64
    ensures { result ≡ greatest named_by_step steps }
{
    let mut most: u64 = 0;
    while let Some(next) = steps.next() {
        most = most.max(named_by_step(next));
    }
    most
}

pub(crate) fn named_by_place(place: &Place<'_>) -> u64
    ensures { result ≡ named_by_place place.now }
{
    named_by(place.pointer).max(named_by_steps(place.projections.clone()))
}

fn named_by_argument(argument: GenericArg) -> u64
    ensures { result ≡ named_by_argument argument }
{
    match argument {
        GenericArg::Known(_) => 0,
        GenericArg::FromTable(table) | GenericArg::TablePart(table, _) => named_by(table),
    }
}

fn named_by_arguments(mut arguments: List<'_, GenericArg>) -> u64
    ensures { result ≡ greatest named_by_argument arguments }
{
    let mut most: u64 = 0;
    while let Some(next) = arguments.next() {
        most = most.max(named_by_argument(next));
    }
    most
}

fn named_by_callee(callee: &FunctionRef<'_>) -> u64
    ensures { result ≡ named_by_callee callee.now }
{
    match callee {
        FunctionRef::Function(_, given) => named_by_arguments(given.clone()),
        FunctionRef::Method(table, _, _, given) => named_by_argument(*table).max(named_by_arguments(
            given.clone(),
        )),
        FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => named_by(*pointer),
    }
}

fn named_by_rvalue(rvalue: &Rvalue<'_>) -> u64
    ensures { result ≡ named_by_rvalue rvalue.now }
{
    match rvalue {
        Rvalue::Operand(source)
        | Rvalue::Unary(_, _, source)
        | Rvalue::Cast(_, _, source)
        | Rvalue::TruncatingCast(_, _, source)
        | Rvalue::SaturatingCast(_, _, source)
        | Rvalue::BitCast(_, _, source)
        | Rvalue::RoundingCast(_, _, _, source)
        | Rvalue::ChooseBits(_, source)
        | Rvalue::Extract(source, _, _)
        | Rvalue::VariantOf(source) => named_by(*source),
        Rvalue::Binary(_, _, left, right) => named_by(*left).max(named_by(*right)),
        Rvalue::MulAdd(_, _, first, second, third) => {
            named_by(*first).max(named_by(*second).max(named_by(*third)))
        }
        Rvalue::Construct(_, _, sources) | Rvalue::Intrinsic(_, sources) => {
            named_by_all(sources.clone())
        }
        Rvalue::Load(at) | Rvalue::AddressOf(at) | Rvalue::VariantAt(at) => named_by_place(at),
        Rvalue::SizeFrom(table) | Rvalue::AlignFrom(table) => named_by_argument(*table),
        Rvalue::IsSame(left, right) => named_by_argument(*left).max(named_by_argument(*right)),
        Rvalue::FunctionPointer(callee) => named_by_callee(callee),
        _ => 0,
    }
}

/// Apart from the statements inside it.
pub(crate) fn named_by_leaf(statement: &Statement<'_>) -> u64
    ensures { result ≡ named_by_leaf statement.now }
{
    match statement {
        Statement::Assign(local, value) => named_by_local(*local).max(named_by_rvalue(value)),
        Statement::Store(at, value) => named_by_place(at).max(named_by(*value)),
        Statement::Vector(local, op) => {
            let (first, second, third) = inputs::of_vector(*local, op);
            named_by_local(*local).max(named_by(first).max(named_by(second).max(named_by(third))))
        }
        Statement::Bulk(local, _, sources) => {
            named_by_local(*local).max(named_by_all(sources.clone()))
        }
        Statement::Call(local, callee, sources) => {
            named_by_local(*local).max(named_by_callee(callee).max(named_by_all(sources.clone())))
        }
        Statement::ReadConstant(local, table, ..) => {
            named_by_local(*local).max(named_by_argument(*table))
        }
        Statement::WithStorage(local, ..) => named_by_local(*local),
        Statement::Cond(value, ..) | Statement::Switch(value, ..) | Statement::Return(value) => {
            named_by(*value)
        }
        _ => 0,
    }
}
