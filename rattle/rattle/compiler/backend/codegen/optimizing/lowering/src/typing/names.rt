// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether what a statement names exists, and whether its layout is known.

use super::Context;
use crate::function::inputs;
use limits::MAX_TERMS;
use mir::{
    FunctionRef, GenericArg, List, Local, Operand, Place, Projection, Rvalue, Statement, TermIndex,
    Ty,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Named {
    /// A local that the function lacks, or a term that no table has.
    Missing,
    /// A type with no layout here.
    Open,
    Closed,
}

impl Named {
    pub(super) fn and(self, other: Named) -> Named {
        match (self, other) {
            (Named::Missing, _) | (_, Named::Missing) => Named::Missing,
            (Named::Open, _) | (_, Named::Open) => Named::Open,
            _ => Named::Closed,
        }
    }
}

fn term(term: TermIndex) -> Named {
    if term < MAX_TERMS {
        Named::Closed
    } else {
        Named::Missing
    }
}

pub(super) fn ty(context: &Context<'_>, ty: Ty) -> Named {
    let Ty::Term(index) = ty else {
        return Named::Closed;
    };
    if context.layouts.shape(ty).is_some() {
        return Named::Closed;
    }
    term(index).and(Named::Open)
}

pub(super) fn operand(context: &Context<'_>, operand: Operand) -> Named {
    match operand {
        Operand::Copy(source) => local(context, source),
        Operand::Constant(own, _) | Operand::WideConstant(own, _) => ty(context, own),
    }
}

pub(super) fn local(context: &Context<'_>, local: Local) -> Named {
    match context.shapes.get(local as usize) {
        Some(Some(_)) => Named::Closed,
        Some(None) => Named::Open,
        None => Named::Missing,
    }
}

fn operands(context: &Context<'_>, operands: &List<'_, Operand>) -> Named {
    let mut named = Named::Closed;
    for next in operands.clone() {
        named = named.and(operand(context, next));
    }
    named
}

pub(super) fn place(context: &Context<'_>, place: &Place<'_>) -> Named {
    let mut named = operand(context, place.pointer).and(ty(context, place.ty));
    for projection in place.projections.clone() {
        if let Projection::Element(count) | Projection::Further(count) = projection {
            named = named.and(operand(context, count));
        }
    }
    named
}

fn argument(context: &Context<'_>, argument: GenericArg) -> Named {
    match argument {
        GenericArg::Known(index) => term(index),
        GenericArg::FromTable(pointer) | GenericArg::TablePart(pointer, _) => {
            operand(context, pointer)
        }
    }
}

fn arguments(context: &Context<'_>, arguments: &List<'_, GenericArg>) -> Named {
    let mut named = Named::Closed;
    for next in arguments.clone() {
        named = named.and(argument(context, next));
    }
    named
}

fn function(context: &Context<'_>, function: &FunctionRef<'_>) -> Named {
    match function {
        FunctionRef::Function(_, given) => arguments(context, given),
        FunctionRef::Method(witness, _, _, given) => {
            argument(context, *witness).and(arguments(context, given))
        }
        FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => {
            operand(context, *pointer)
        }
    }
}

/// The type of the place that it reaches, or of what it measures.
pub(super) fn stated(context: &Context<'_>, rvalue: &Rvalue<'_>) -> Named {
    match rvalue {
        Rvalue::Load(at) | Rvalue::AddressOf(at) | Rvalue::VariantAt(at) => ty(context, at.ty),
        Rvalue::SizeOf(measured) | Rvalue::AlignOf(measured) => ty(context, *measured),
        _ => Named::Closed,
    }
}

fn rvalue(context: &Context<'_>, rvalue: &Rvalue<'_>) -> Named {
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
        | Rvalue::VariantOf(source) => operand(context, *source),
        Rvalue::Binary(_, _, left, right) => operand(context, *left).and(operand(context, *right)),
        Rvalue::MulAdd(_, _, first, second, third) => operand(context, *first)
            .and(operand(context, *second))
            .and(operand(context, *third)),
        Rvalue::Construct(_, _, sources) | Rvalue::Intrinsic(_, sources) => {
            operands(context, sources)
        }
        Rvalue::Load(at) | Rvalue::AddressOf(at) | Rvalue::VariantAt(at) => place(context, at),
        Rvalue::SizeOf(measured) | Rvalue::AlignOf(measured) => ty(context, *measured),
        Rvalue::SizeFrom(given) | Rvalue::AlignFrom(given) => argument(context, *given),
        Rvalue::IsSame(left, right) => argument(context, *left).and(argument(context, *right)),
        Rvalue::ConstValue(index) | Rvalue::TablePointer(index) => term(*index),
        Rvalue::FunctionPointer(named) => function(context, named),
        Rvalue::CFunctionPointer(_) | Rvalue::StaticPointer(_) | Rvalue::ThreadLocalPointer(_) => {
            Named::Closed
        }
    }
}

/// The lowering declines the other statements without reading them.
pub(super) fn leaf(context: &Context<'_>, statement: &Statement<'_>) -> Named {
    match statement {
        Statement::Assign(target, value) => local(context, *target).and(rvalue(context, value)),
        Statement::Store(at, value) => place(context, at).and(operand(context, *value)),
        Statement::Vector(target, op) => {
            let (first, second, third) = inputs::of_vector(*target, op);
            local(context, *target)
                .and(operand(context, first))
                .and(operand(context, second))
                .and(operand(context, third))
        }
        Statement::Bulk(target, _, sources) => {
            local(context, *target).and(operands(context, sources))
        }
        Statement::Call(target, callee, sources) => local(context, *target)
            .and(function(context, callee))
            .and(operands(context, sources)),
        Statement::Return(value) => operand(context, *value),
        _ => Named::Closed,
    }
}
