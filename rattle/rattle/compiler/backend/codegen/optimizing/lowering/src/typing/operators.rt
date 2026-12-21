// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators and casts, which go by the types that they state.

use super::Context;
use crate::scalar::Scalar;
use layout::Kind;
use mir::{BinaryOp, Operand, Ty, UnaryOp};

fn scalar(context: &Context<'_>, ty: Ty) -> Option<Scalar> {
    if let Some(found) = Scalar::of(ty) {
        return Some(found);
    }
    match context.layouts.kind(context.layouts.shape(ty)?) {
        Kind::Scalar(own) => Scalar::of(own),
        _ => None,
    }
}

fn is_float(context: &Context<'_>, ty: Ty) -> bool {
    matches!(scalar(context, ty), Some(Scalar::Float(_)))
}

fn holds_float(context: &Context<'_>, operand: Operand) -> bool {
    match context.type_of(operand) {
        Some(ty) => is_float(context, ty),
        None => false,
    }
}

/// The code for 128 bits loads all of an operand.
fn fits_long(context: &Context<'_>, operand: Operand) -> bool {
    match context.size_of(operand) {
        Some(size) => size <= 16,
        None => false,
    }
}

fn is_for_floats_only(op: UnaryOp) -> bool {
    matches!(
        op,
        UnaryOp::IsNan | UnaryOp::Canonical | UnaryOp::Sqrt(_) | UnaryOp::ToWhole(..)
    )
}

pub(super) fn unary(context: &Context<'_>, op: UnaryOp, ty: Ty, operand: Operand) -> bool {
    match scalar(context, ty) {
        Some(Scalar::Bool) => true,
        Some(Scalar::Int(_)) => !is_for_floats_only(op),
        Some(Scalar::Long(_)) => fits_long(context, operand),
        Some(Scalar::Float(_)) => is_for_floats_only(op)
            || matches!(op, UnaryOp::Neg | UnaryOp::Abs(_)),
        None => false,
    }
}

pub(super) fn binary(
    context: &Context<'_>,
    op: BinaryOp,
    ty: Ty,
    left: Operand,
    right: Operand,
) -> bool {
    match (scalar(context, ty), op) {
        (None, _) => false,
        (Some(Scalar::Long(_)), _) => fits_long(context, left) && fits_long(context, right),
        (_, BinaryOp::CopySign) => holds_float(context, left) && holds_float(context, right),
        (Some(Scalar::Float(_)), _) => true,
        _ => !matches!(op, BinaryOp::Minimum(_) | BinaryOp::Maximum(_)),
    }
}

pub(super) fn mul_add(context: &Context<'_>, ty: Ty) -> bool {
    is_float(context, ty)
}

pub(super) fn cast(context: &Context<'_>, from: Ty, to: Ty, operand: Operand) -> bool {
    match (scalar(context, from), scalar(context, to)) {
        (None, _) | (_, None) => false,
        (Some(Scalar::Long(_)), _) | (_, Some(Scalar::Long(_))) => fits_long(context, operand),
        (_, Some(Scalar::Bool)) => false,
        _ => true,
    }
}
