// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scalar that is gathered from a vector's lanes.

ghost { from Rattle.mir.specs.Meaning use binary_op_of, mask_of, operand_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits, EmitsUsing, Settles };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from, scalar_from };
ghost { from Rattle.x64_backend.specs.Statements.Vectors use AddBit, AddLane, AddPair };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost { from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise use EachLane };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, Scalar};
use crate::long::Long;
use crate::long::values::is_long;
use crate::refusal::Refusal;
use crate::vector::lanes::{Lanes, end_lanes, fetch, lane_repr, start_lanes, test_mask, vector_in};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem};
use assembler::{Address, AluOp, ShiftOp};
use mir::{BinaryOp, IntTy, Local, Mask, Operand};

pub fn to_bitmask(pass: &mut Codegen<'_>, target: Local, source: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.ToBitmask plan pass.old.depth target (operand_of source)))
    }
{
    let from = vector_in(pass, source)?;
    let mask = mask_for(lane_repr(pass, from)?, source);

    let lanes = start_lanes(pass, from)?;
    pass.emit(Mov(Rax, Imm(0)));
    let total = pass.spill(Rax)?;
    add_bits(pass, lanes, total, mask)?;
    pass.emit(Mov(Rax, Mem(total)));
    pass.store_scalar(target)?;
    Ok(())
}

fn mask_for(lane: Repr, source: Operand) -> Mask
    ensures {
        (plan : Plan) → mask_of result ≡ spec.mask_for plan (repr_from lane) (operand_of source)
    }
{
    match lane {
        Repr::Scalar(Scalar::Bool) => Mask::TrueLanes(source),
        _ => Mask::TopBits(source),
    }
}

fn add_bits(pass: &mut Codegen<'_>, lanes: Lanes, total: Address, mask: Mask) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. EachLane lanes.depth (AddBit plan lanes.depth total (mask_of mask))))
    }
{
    let start = pass.fresh_label();
    let to_start = start.label();

    pass.bind_label(start);
    test_mask(pass, lanes, mask)?;
    pass.emit(Mov(Rcx, Mem(lanes.index)));
    pass.emit(Shift(ShiftOp::Shl, Rax));
    pass.emit(Alu(AluOp::Or, Rax, Mem(total)));
    pass.store(total, Rax);
    end_lanes(pass, lanes, to_start);
    Ok(())
}

pub fn fold(
    pass: &mut Codegen<'_>,
    target: Local,
    op: BinaryOp,
    start: Operand,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.Fold plan pass.old.depth target
              (binary_op_of op)
              (operand_of start)
              (operand_of source)))
    }
{
    if is_long(pass, pass.operand_repr(start)?) {
        fold_pairs(pass, target, op, start, source)?;
    } else {
        fold_words(pass, target, op, start, source)?;
    }
    Ok(())
}

fn fold_words(
    pass: &mut Codegen<'_>,
    target: Local,
    op: BinaryOp,
    start: Operand,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.FoldWords plan pass.old.depth target
              (binary_op_of op)
              (operand_of start)
              (operand_of source)))
    }
{
    let from = vector_in(pass, source)?;
    let scalar = pass.operand_repr(start)?.expect_scalar()?;
    check_kind(pass, op, scalar)?;

    let lanes = start_lanes(pass, from)?;
    pass.load_scalar(Rax, start)?;
    let total = pass.spill(Rax)?;
    add_lanes(pass, lanes, total, op, scalar, source)?;
    pass.emit(Mov(Rax, Mem(total)));
    pass.store_scalar(target)?;
    Ok(())
}

/// A total of 128 bits is kept in the target.
fn fold_pairs(
    pass: &mut Codegen<'_>,
    target: Local,
    op: BinaryOp,
    start: Operand,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.FoldPairs plan pass.old.depth target
              (binary_op_of op)
              (operand_of start)
              (operand_of source)))
    }
{
    let from = vector_in(pass, source)?;
    if !keeps_kind(op, Scalar::Int(IntTy::U64)) {
        pass.unproved()?;
        return compare_lane(pass, target, op, start, from);
    }
    let Some(long) = pass.as_long(pass.operand_repr(Operand::Copy(target))?) else {
        return Err(Refusal::IllTyped);
    };

    let lanes = start_lanes(pass, from)?;
    pass.load_long(Rax, Rdx, start)?;
    pass.store_long(target)?;
    add_pairs(pass, lanes, target, op, long, source)?;
    Ok(())
}

fn keeps_kind(op: BinaryOp, scalar: Scalar) -> bool
    ensures { result ≡ spec.keeps_kind (binary_op_of op) (scalar_from scalar) }
{
    if let Scalar::Bool = scalar {
        return true;
    }
    !matches!(
        op,
        BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge
            | BinaryOp::ThreeWay
    )
}

/// A comparison of words takes the same code, which has no proof.
fn check_kind(pass: &Codegen<'_>, op: BinaryOp, scalar: Scalar) -> Result<(), Refusal>
    ensures {
        OnOk result (
          pass.now.proved_only ≡ true
          → spec.keeps_kind (binary_op_of op) (scalar_from scalar) ≡ true)
    }
{
    if !keeps_kind(op, scalar) {
        pass.unproved()?;
    }
    Ok(())
}

fn add_lanes(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    total: Address,
    op: BinaryOp,
    scalar: Scalar,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan. EachLane lanes.depth (
            AddLane plan lanes.depth total
              (binary_op_of op)
              (scalar_from scalar)
              (operand_of source))))
    }
{
    let start = pass.fresh_label();
    let to_start = start.label();

    pass.bind_label(start);
    let lane = fetch(pass, lanes, source)?;
    pass.emit(Mov(Rax, Mem(total)));
    pass.binary(op, scalar, lane)?;
    pass.store(total, Rax);
    end_lanes(pass, lanes, to_start);
    Ok(())
}

fn add_pairs(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    target: Local,
    op: BinaryOp,
    long: Long,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan. EachLane lanes.depth (
            AddPair plan lanes.depth pass.old.depth target
              (binary_op_of op)
              long.signed
              (operand_of source))))
    }
{
    let start = pass.fresh_label();
    let to_start = start.label();

    pass.bind_label(start);
    let lane = fetch(pass, lanes, source)?;
    pass.long_binary(op, long, Operand::Copy(target), lane)?;
    pass.store_long(target)?;
    end_lanes(pass, lanes, to_start);
    Ok(())
}

/// The result is narrower than the start, so the vector has a single lane.
fn compare_lane(
    pass: &mut Codegen<'_>,
    target: Local,
    op: BinaryOp,
    start: Operand,
    from: Local,
) -> Result<(), Refusal>
    ensures { OnOk result (Settles pass.old pass.new) }
{
    let lanes = start_lanes(pass, from)?;
    let lane = fetch(pass, lanes, Operand::Copy(from))?;

    pass.any_binary(op, pass.operand_repr(start)?, start, lane)?;
    pass.store_long(target)
}
