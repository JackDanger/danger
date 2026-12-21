// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which locals a statement reads and assigns. The bodies inside it don't count.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of, vector_op_of };
ghost { from Rattle.mir_optimizer.specs.Copies use may_be_pure, may_be_pure_vector };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Among };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use AssignsOnly, NamesOnly, below };
ghost { from RattleDenotation.Tables use if_late, late_method };
ghost { from RattleLanguage.Options use is_some };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome, MatchOption };

use mir::{FunctionRef, GenericArg, Intrinsic, Local, Rvalue, Statement, VectorOp};

#[inline]
pub fn target_of(statement: &Statement<'_>) -> Option<Local>
    ensures assigns {
        (all : List ℕ)
        → MatchOption result
            (AssignsOnly (λ x. Among x all) (statement_of statement.now))
            λ it. AssignsOnly (λ x. Among x all) (statement_of statement.now) ↔ Among it all
    }
    ensures names {
        IfSome result
          λ it. (count : ℕ) → NamesOnly (below count) (statement_of statement.now) → it < count
    }
{
    match statement {
        Statement::Assign(target, _)
        | Statement::Vector(target, _)
        | Statement::Bulk(target, _, _)
        | Statement::Call(target, _, _)
        | Statement::WithStorage(target, _, _) => Some(*target),
        _ => None,
    }
}

/// Whether an assignment of this can be dropped if nothing reads it.
#[inline]
pub fn is_removable(rvalue: &Rvalue<'_>) -> bool
    ensures { result ≡ may_be_pure (rvalue_of rvalue.now) }
{
    match rvalue {
        Rvalue::Intrinsic(intrinsic, _) => matches!(
            intrinsic,
            Intrinsic::Wide(..)
                | Intrinsic::FunnelShl
                | Intrinsic::FunnelShr
                | Intrinsic::Select(_)
                | Intrinsic::Repeat(_)
                | Intrinsic::Transmute(..)
                | Intrinsic::Offset
                | Intrinsic::Distance
                | Intrinsic::Addr
                | Intrinsic::WithAddr
        ),
        Rvalue::FunctionPointer(callee) => matches!(callee, FunctionRef::Function(..)),

        // The first three abort if a table's part is too deep, and the last may allocate.
        Rvalue::SizeFrom(_)
        | Rvalue::AlignFrom(_)
        | Rvalue::IsSame(..)
        | Rvalue::ThreadLocalPointer(_) => false,
        _ => true,
    }
}

/// The same for a vector statement.
pub fn is_removable_vector(operation: &VectorOp<'_>) -> bool
    ensures { result ≡ may_be_pure_vector (vector_op_of operation.now) }
{
    match operation {
        VectorOp::EachLane(lane) => works_on_lanes(lane) && is_removable(lane),
        VectorOp::MaskedStore(..) | VectorOp::Scatter(..) => false,
        _ => true,
    }
}

pub fn works_on_lanes(lane: &Rvalue<'_>) -> bool
    ensures { result ≡ Syntax.works_on_lanes (rvalue_of lane.now) }
{
    match lane {
        Rvalue::Intrinsic(intrinsic, _) => matches!(
            intrinsic,
            Intrinsic::Offset
                | Intrinsic::Addr
                | Intrinsic::WithAddr
                | Intrinsic::ExposeProvenance
                | Intrinsic::WithExposedProvenance
                | Intrinsic::FunnelShl
                | Intrinsic::FunnelShr
        ),
        Rvalue::Operand(_)
        | Rvalue::Unary(..)
        | Rvalue::Binary(..)
        | Rvalue::MulAdd(..)
        | Rvalue::Cast(..)
        | Rvalue::TruncatingCast(..)
        | Rvalue::SaturatingCast(..)
        | Rvalue::RoundingCast(..)
        | Rvalue::BitCast(..)
        | Rvalue::ChooseBits(..) => true,
        _ => false,
    }
}

/// It names a generic method of a `dyn`, whose table is built only then.
#[inline]
pub fn is_late(statement: &Statement<'_>) -> bool
    ensures { result ≡ is_some (late_method (statement_of statement.now)) }
{
    match statement {
        Statement::Call(_, name, _) | Statement::Assign(_, Rvalue::FunctionPointer(name)) => {
            is_late_name(name)
        }
        _ => false,
    }
}

#[inline]
fn is_late_name(name: &FunctionRef<'_>) -> bool
    ensures { result ≡ is_some (if_late (function_ref_of name.now)) }
{
    match name {
        FunctionRef::Method(GenericArg::Known(_), ..) => false,
        FunctionRef::Method(_, _, _, arguments) => arguments.len() > 0,
        _ => false,
    }
}
