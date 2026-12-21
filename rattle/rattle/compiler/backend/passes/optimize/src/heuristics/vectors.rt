// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The work on vectors that the optimizing backends leave alone. Inlining it would cost the whole
//! caller its optimized code.

use mir::{
    BinaryOp, Function, IntTy, List, Mask, Operand, Preorder, Rvalue, Statement, Term, Ty, VectorOp,
};

const MOST_LANES: u32 = 64;

pub fn has_rare_vectors(function: &Function<'_>) -> bool {
    if !has_vector_type(function.generics.terms.clone()) {
        return false;
    }
    let has_rare_type = has_rare_type(function.generics.terms.clone());
    let mut walk = Preorder::new(function.body.clone(), ());
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Vector(_, operation) = statement
            && (is_rare(operation, has_rare_type) || stays_unknown(operation, function))
        {
            return true;
        }
        walk.enter(statement, ());
    }
    false
}

/// Whether no caller can tell a shuffle's indices: they are no parameter, and come from no number
/// that is one.
fn stays_unknown(operation: &VectorOp<'_>, function: &Function<'_>) -> bool {
    let VectorOp::ShuffleBy(_, _, Operand::Copy(indices)) = operation else {
        return false;
    };
    let mut parameters = function.parameters.clone();
    if (*indices as usize) < parameters.len() {
        return false;
    }
    while let Some(parameter) = parameters.next() {
        if matches!(parameter, Ty::Int(_) | Ty::Usize | Ty::Isize) {
            return false;
        }
    }
    true
}

/// Work on vectors reads or writes a local of such a type.
fn has_vector_type<'a>(mut terms: List<'a, Term<'a>>) -> bool {
    while let Some(term) = terms.next() {
        if matches!(term, Term::FixedSimd(..) | Term::Simd(..)) {
            return true;
        }
    }
    false
}

fn has_rare_type<'a>(mut terms: List<'a, Term<'a>>) -> bool {
    while let Some(term) = terms.next() {
        if let Term::FixedSimd(lane, count) = term
            && (count > MOST_LANES || is_rare_lane(lane))
        {
            return true;
        }
    }
    false
}

fn is_rare_lane(lane: Ty) -> bool {
    matches!(
        lane,
        Ty::Bool | Ty::RawPointer | Ty::NonNull | Ty::Int(IntTy::U128 | IntTy::I128)
    )
}

/// A copy works on any vector.
fn is_rare(operation: &VectorOp<'_>, has_rare_type: bool) -> bool {
    match operation {
        VectorOp::FromArray(_) | VectorOp::ToArray(_) | VectorOp::Reinterpret(_) => false,
        VectorOp::EachLane(lane) | VectorOp::AllOnesIf(lane) => has_rare_type | is_rare_value(lane),
        VectorOp::Fold(op, _, _) => has_rare_type | !reduces(*op),
        VectorOp::Select(Mask::TopBits(_) | Mask::SetBits(_), _, _)
        | VectorOp::ToBitmask(_)
        | VectorOp::LaneIndices
        | VectorOp::GetLane(..)
        | VectorOp::SetLane(..)
        | VectorOp::Shuffle(..)
        | VectorOp::ShuffleBy(..)
        | VectorOp::Swizzle(..) => has_rare_type,
        _ => true,
    }
}

fn is_rare_value(lane: &Rvalue<'_>) -> bool {
    matches!(
        lane,
        Rvalue::Intrinsic(..)
            | Rvalue::Binary(
                BinaryOp::CarrylessMul
                    | BinaryOp::CopySign
                    | BinaryOp::Minimum(_)
                    | BinaryOp::Maximum(_),
                ..
            )
    )
}

fn reduces(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Add(_)
            | BinaryOp::Sub(_)
            | BinaryOp::Mul(_)
            | BinaryOp::Min(_)
            | BinaryOp::Max(_)
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
    )
}
