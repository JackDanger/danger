// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same for the statements on vectors.

ghost { from Rattle.mir.specs.Meaning use mask_of, operand_of, rvalue_of, vector_op_of };
ghost {
  from Rattle.specializer.specs.Internal.Leaves use Adds, CanRemake, Gives, Holds, Lists, Remade
};
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleSpecializer.Leaves use lane_parts, mask_left, tested_by, vector_parts };

use super::{
    Mentions, Replay, list_cast, list_intrinsic, list_operands, replay_intrinsic, replay_operands,
};
use mir::{Mask, Operand, Rvalue, VectorOp};

/// A masked access may leave an operand unread, which the rules can't follow.
#[never_panics]
pub fn can_copy(op: &VectorOp<'_>) -> bool
    ensures { IsTrue result → is_some (vector_parts (vector_op_of op.now)) ≡ true }
{
    match op {
        VectorOp::EachLane(value) => is_for_lanes(value),
        VectorOp::AllOnesIf(test) => is_for_lanes(test),
        VectorOp::MaskedLoad(..)
        | VectorOp::Gather(..)
        | VectorOp::MaskedStore(..)
        | VectorOp::Scatter(..) => false,
        _ => true,
    }
}

#[never_panics]
fn is_for_lanes(value: &Rvalue<'_>) -> bool
    ensures { IsTrue result → is_some (lane_parts (rvalue_of value.now)) ≡ true }
{
    matches!(
        value,
        Rvalue::Operand(_)
            | Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::MulAdd(..)
            | Rvalue::Cast(..)
            | Rvalue::TruncatingCast(..)
            | Rvalue::SaturatingCast(..)
            | Rvalue::BitCast(..)
            | Rvalue::RoundingCast(..)
            | Rvalue::ChooseBits(..)
            | Rvalue::Intrinsic(..)
    )
}

#[never_panics]
pub(super) fn list(op: VectorOp<'_>, out: &mut Mentions)
    ensures { Lists out.old out.new (vector_parts (vector_op_of op)) }
{
    match op {
        VectorOp::EachLane(value) => list_lane(value, out),
        VectorOp::AllOnesIf(test) => list_lane(test, out),
        VectorOp::LaneIndices => {}
        VectorOp::Select(mask, a, b) => {
            list_mask(mask, out);
            list_two(a, b, out);
        }
        VectorOp::Fold(_, a, b) => list_two(a, b, out),
        VectorOp::GetLane(a, b) => list_two(a, b, out),
        VectorOp::SetLane(a, b, c) => list_three(a, b, c, out),
        VectorOp::Shuffle(a, b, _) => list_two(a, b, out),
        VectorOp::ShuffleBy(a, b, c) => list_three(a, b, c, out),
        VectorOp::Swizzle(_, a, b) => list_two(a, b, out),
        VectorOp::ToBools(mask) => list_mask(mask, out),
        VectorOp::ToBitmask(a) => out.operand(a),
        VectorOp::FromArray(a) => out.operand(a),
        VectorOp::ToArray(a) => out.operand(a),
        VectorOp::Reinterpret(a) => out.operand(a),
        VectorOp::Sha256Rounds(a, b) => list_two(a, b, out),
        VectorOp::Sha256Schedule(a) => out.operand(a),
        _ => {}
    }
}

#[never_panics]
fn list_lane(value: Rvalue<'_>, out: &mut Mentions)
    ensures { Lists out.old out.new (lane_parts (rvalue_of value)) }
{
    match value {
        Rvalue::Operand(a) => out.operand(a),
        Rvalue::Unary(_, ty, a) => {
            out.ty(ty);
            out.operand(a);
        }
        Rvalue::Binary(_, ty, a, b) => {
            out.ty(ty);
            list_two(a, b, out);
        }
        Rvalue::MulAdd(_, ty, a, b, c) => {
            out.ty(ty);
            list_three(a, b, c, out);
        }
        Rvalue::Cast(from, to, a) => list_cast(from, to, a, out),
        Rvalue::TruncatingCast(from, to, a) => list_cast(from, to, a, out),
        Rvalue::SaturatingCast(from, to, a) => list_cast(from, to, a, out),
        Rvalue::BitCast(from, to, a) => list_cast(from, to, a, out),
        Rvalue::RoundingCast(_, from, to, a) => list_cast(from, to, a, out),
        Rvalue::ChooseBits(_, a) => out.operand(a),
        Rvalue::Intrinsic(intrinsic, operands) => {
            list_intrinsic(intrinsic, out);
            list_operands(operands, out);
        }
        _ => {}
    }
}

#[never_panics]
fn list_mask(mask: Mask, out: &mut Mentions)
    ensures { Adds out.old out.new [ tested_by (mask_of mask) ] [] }
{
    match mask {
        Mask::TrueLanes(it) => out.operand(it),
        Mask::TopBits(it) => out.operand(it),
        Mask::SetBits(it) => out.operand(it),
        Mask::FirstLanes(it) => out.operand(it),
    }
}

#[never_panics]
fn list_two(a: Operand, b: Operand, out: &mut Mentions)
    ensures { Adds out.old out.new [ operand_of a, operand_of b ] [] }
{
    out.operand(a);
    out.operand(b);
}

#[never_panics]
fn list_three(a: Operand, b: Operand, c: Operand, out: &mut Mentions)
    ensures { Adds out.old out.new [ operand_of a, operand_of b, operand_of c ] [] }
{
    out.operand(a);
    list_two(b, c, out);
}

#[never_panics]
pub(super) fn replay<'b>(
    op: VectorOp<'b>,
    from: &mut Replay,
    buffer: &'b mut Vec<Operand>,
) -> VectorOp<'b>
    requires { CanRemake from.old (vector_parts (vector_op_of op)) }
    ensures {
        Remade from.old from.new
          (vector_parts (vector_op_of op))
          (vector_parts (vector_op_of result))
    }
{
    match op {
        VectorOp::EachLane(value) => VectorOp::EachLane(replay_lane(value, from, buffer)),
        VectorOp::AllOnesIf(test) => VectorOp::AllOnesIf(replay_lane(test, from, buffer)),
        VectorOp::LaneIndices => VectorOp::LaneIndices,
        VectorOp::Select(mask, ..) => {
            let (mask, (a, b)) = (replay_mask(mask, from), from.two());
            VectorOp::Select(mask, a, b)
        }
        VectorOp::Fold(with, ..) => {
            let (a, b) = from.two();
            VectorOp::Fold(with, a, b)
        }
        VectorOp::GetLane(..) => {
            let (a, b) = from.two();
            VectorOp::GetLane(a, b)
        }
        VectorOp::SetLane(..) => {
            let (a, (b, c)) = (from.one(), from.two());
            VectorOp::SetLane(a, b, c)
        }
        VectorOp::Shuffle(_, _, indices) => {
            let (a, b) = from.two();
            VectorOp::Shuffle(a, b, indices)
        }
        VectorOp::ShuffleBy(..) => {
            let (a, (b, c)) = (from.one(), from.two());
            VectorOp::ShuffleBy(a, b, c)
        }
        VectorOp::Swizzle(block, ..) => {
            let (a, b) = from.two();
            VectorOp::Swizzle(block, a, b)
        }
        VectorOp::ToBools(mask) => VectorOp::ToBools(replay_mask(mask, from)),
        VectorOp::ToBitmask(_) => VectorOp::ToBitmask(from.one()),
        VectorOp::FromArray(_) => VectorOp::FromArray(from.one()),
        VectorOp::ToArray(_) => VectorOp::ToArray(from.one()),
        VectorOp::Reinterpret(_) => VectorOp::Reinterpret(from.one()),
        VectorOp::Sha256Rounds(..) => {
            let (a, b) = from.two();
            VectorOp::Sha256Rounds(a, b)
        }
        VectorOp::Sha256Schedule(_) => VectorOp::Sha256Schedule(from.one()),
        _ => unreachable!(),
    }
}

#[never_panics]
fn replay_lane<'b>(value: Rvalue<'b>, from: &mut Replay, buffer: &'b mut Vec<Operand>) -> Rvalue<'b>
    requires { CanRemake from.old (lane_parts (rvalue_of value)) }
    ensures {
        Remade from.old from.new
          (lane_parts (rvalue_of value))
          (lane_parts (rvalue_of result))
    }
{
    match value {
        Rvalue::Operand(_) => Rvalue::Operand(from.one()),
        Rvalue::Unary(op, ..) => {
            let (ty, a) = (from.ty(), from.one());
            Rvalue::Unary(op, ty, a)
        }
        Rvalue::Binary(op, ..) => {
            let (ty, (a, b)) = (from.ty(), from.two());
            Rvalue::Binary(op, ty, a, b)
        }
        Rvalue::MulAdd(mode, ..) => {
            let (ty, a, (b, c)) = (from.ty(), from.one(), from.two());
            Rvalue::MulAdd(mode, ty, a, b, c)
        }
        Rvalue::Cast(..) => {
            let (old, new, a) = (from.ty(), from.ty(), from.one());
            Rvalue::Cast(old, new, a)
        }
        Rvalue::TruncatingCast(..) => {
            let (old, new, a) = (from.ty(), from.ty(), from.one());
            Rvalue::TruncatingCast(old, new, a)
        }
        Rvalue::SaturatingCast(..) => {
            let (old, new, a) = (from.ty(), from.ty(), from.one());
            Rvalue::SaturatingCast(old, new, a)
        }
        Rvalue::BitCast(..) => {
            let (old, new, a) = (from.ty(), from.ty(), from.one());
            Rvalue::BitCast(old, new, a)
        }
        Rvalue::RoundingCast(mode, ..) => {
            let (old, new, a) = (from.ty(), from.ty(), from.one());
            Rvalue::RoundingCast(mode, old, new, a)
        }
        Rvalue::ChooseBits(format, _) => Rvalue::ChooseBits(format, from.one()),
        Rvalue::Intrinsic(intrinsic, operands) => {
            let intrinsic = replay_intrinsic(intrinsic, from);
            Rvalue::Intrinsic(intrinsic, replay_operands(operands.len(), from, buffer))
        }
        _ => unreachable!(),
    }
}

#[never_panics]
fn replay_mask(mask: Mask, from: &mut Replay) -> Mask
    requires { Holds from.old 1 0 }
    ensures {
        Gives false from.old from.new [ tested_by (mask_of result) ] []
        × (mask_left (mask_of result) ≡ mask_left (mask_of mask))
    }
{
    match mask {
        Mask::TrueLanes(_) => Mask::TrueLanes(from.one()),
        Mask::TopBits(_) => Mask::TopBits(from.one()),
        Mask::SetBits(_) => Mask::SetBits(from.one()),
        Mask::FirstLanes(_) => Mask::FirstLanes(from.one()),
    }
}
