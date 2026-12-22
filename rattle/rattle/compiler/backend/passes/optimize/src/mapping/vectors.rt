// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same for operations on vectors.

ghost { from Rattle.mir.specs.Meaning use mask_of, rvalue_of, vector_op_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    Given, OperandIn, Retypes, RvalueIn, StillReads, VectorIn
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use Bounded, IsAllowed, IsSteady, allowed, below
};
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsLanewise, Shows };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleLanguage.Syntax use works_on_lanes };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Matching use SameRvalue };
ghost { from RattleMirOptimizer.Promote.Reads use mask_operand, operands_of, vector_operands };
ghost { from RattleMirOptimizer.Vectors use SameMask, SameVector };

use super::{Mapping, map_operands};
use mir::{Mask, Operand, Rvalue, VectorOp};

pub fn map_vector<'b, M: Mapping>(
    operation: VectorOp<'b>,
    map: &mut M,
    buffer: &'b mut Vec<Operand>,
) -> VectorOp<'b>
    requires lanes { IsLanewise (vector_op_of operation) }
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names {
        All (IsAllowed (allowed M-Mapping.scoping map.old)) (vector_operands (vector_op_of operation))
    }
    requires typed { Given M-Mapping.reading map.old λ count. VectorIn count (vector_op_of operation) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new λ w.
          SameVector
            (M-Mapping.maps.matching w).Operands
            (SameRvalue (M-Mapping.maps.matching w))
            (vector_op_of operation)
            (vector_op_of result)
    }
    ensures lanes { IsLanewise (vector_op_of result) }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. All (IsAllowed (below count)) (vector_operands (vector_op_of result))
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          VectorIn from (vector_op_of operation) → VectorIn to (vector_op_of result)
    }
{
    match operation {
        VectorOp::EachLane(lane) => VectorOp::EachLane(map_lane(lane, map, buffer)),
        VectorOp::AllOnesIf(test) => VectorOp::AllOnesIf(map_lane(test, map, buffer)),
        VectorOp::LaneIndices => VectorOp::LaneIndices,
        VectorOp::Select(mask, a, b) => {
            VectorOp::Select(map_mask(mask, map), map.operand(a), map.operand(b))
        }
        VectorOp::Fold(op, a, b) => VectorOp::Fold(op, map.operand(a), map.operand(b)),
        VectorOp::GetLane(a, b) => VectorOp::GetLane(map.operand(a), map.operand(b)),
        VectorOp::SetLane(a, b, c) => {
            VectorOp::SetLane(map.operand(a), map.operand(b), map.operand(c))
        }
        VectorOp::Shuffle(a, b, indices) => {
            VectorOp::Shuffle(map.operand(a), map.operand(b), indices)
        }
        VectorOp::ShuffleBy(a, b, c) => {
            VectorOp::ShuffleBy(map.operand(a), map.operand(b), map.operand(c))
        }
        VectorOp::Swizzle(block, a, b) => VectorOp::Swizzle(block, map.operand(a), map.operand(b)),
        VectorOp::ToBools(mask) => VectorOp::ToBools(map_mask(mask, map)),
        VectorOp::ToBitmask(a) => VectorOp::ToBitmask(map.operand(a)),
        VectorOp::FromArray(a) => VectorOp::FromArray(map.operand(a)),
        VectorOp::ToArray(a) => VectorOp::ToArray(map.operand(a)),
        VectorOp::Reinterpret(a) => VectorOp::Reinterpret(map.operand(a)),
        VectorOp::MaskedLoad(mask, a, b) => {
            VectorOp::MaskedLoad(map_mask(mask, map), map.operand(a), map.operand(b))
        }
        VectorOp::Gather(mask, a, b) => {
            VectorOp::Gather(map_mask(mask, map), map.operand(a), map.operand(b))
        }
        VectorOp::MaskedStore(mask, a, b) => {
            VectorOp::MaskedStore(map_mask(mask, map), map.operand(a), map.operand(b))
        }
        VectorOp::Scatter(mask, a, b) => {
            VectorOp::Scatter(map_mask(mask, map), map.operand(a), map.operand(b))
        }
        VectorOp::Sha256Rounds(a, b) => VectorOp::Sha256Rounds(map.operand(a), map.operand(b)),
        VectorOp::Sha256Schedule(a) => VectorOp::Sha256Schedule(map.operand(a)),
    }
}

fn map_mask<M: Mapping>(mask: Mask, map: &mut M) -> Mask
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { IsAllowed (allowed M-Mapping.scoping map.old) (mask_operand (mask_of mask)) }
    requires typed {
        Given M-Mapping.reading map.old λ count. OperandIn count (mask_operand (mask_of mask))
    }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new
          λ w. SameMask (M-Mapping.maps.matching w).Operands (mask_of mask) (mask_of result)
    }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. IsAllowed (below count) (mask_operand (mask_of result))
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new λ from to.
          OperandIn from (mask_operand (mask_of mask))
          → OperandIn to (mask_operand (mask_of result))
    }
{
    match mask {
        Mask::TrueLanes(a) => Mask::TrueLanes(map.operand(a)),
        Mask::TopBits(a) => Mask::TopBits(map.operand(a)),
        Mask::SetBits(a) => Mask::SetBits(map.operand(a)),
        Mask::FirstLanes(a) => Mask::FirstLanes(map.operand(a)),
    }
}

fn map_lane<'b, M: Mapping>(
    lane: Rvalue<'b>,
    map: &mut M,
    buffer: &'b mut Vec<Operand>,
) -> Rvalue<'b>
    requires lanes { IsTrue (works_on_lanes (rvalue_of lane)) }
    requires sound { M-Mapping.scoping.IsSound map.old }
    requires names { All (IsAllowed (allowed M-Mapping.scoping map.old)) (operands_of (rvalue_of lane)) }
    requires typed { Given M-Mapping.reading map.old λ count. RvalueIn count (rvalue_of lane) }
    ensures learns {
        Shows M-Mapping.maps.worlds map.old map.new
          λ w. SameRvalue (M-Mapping.maps.matching w) (rvalue_of lane) (rvalue_of result)
    }
    ensures lanes { IsTrue (works_on_lanes (rvalue_of result)) }
    ensures items { KeepsItems (M-Mapping.table map.old) (M-Mapping.table map.new) }
    ensures steady { IsSteady M-Mapping.scoping map.old map.new }
    ensures room {
        Bounded M-Mapping.scoping map.old map.new
          λ count. All (IsAllowed (below count)) (operands_of (rvalue_of result))
    }
    ensures reads { StillReads M-Mapping.reading map.old map.new }
    ensures typed {
        Retypes M-Mapping.typing map.old map.new
          λ from to. RvalueIn from (rvalue_of lane) → RvalueIn to (rvalue_of result)
    }
{
    match lane {
        Rvalue::Operand(a) => Rvalue::Operand(map.operand(a)),
        Rvalue::Unary(op, ty, a) => Rvalue::Unary(op, map.ty(ty), map.operand(a)),
        Rvalue::Binary(op, ty, a, b) => {
            Rvalue::Binary(op, map.ty(ty), map.operand(a), map.operand(b))
        }
        Rvalue::MulAdd(mode, ty, a, b, c) => Rvalue::MulAdd(
            mode,
            map.ty(ty),
            map.operand(a),
            map.operand(b),
            map.operand(c),
        ),
        Rvalue::Cast(from, to, a) => { Rvalue::Cast(map.ty(from), map.ty(to), map.operand(a)) }
        Rvalue::TruncatingCast(from, to, a) => {
            Rvalue::TruncatingCast(map.ty(from), map.ty(to), map.operand(a))
        }
        Rvalue::SaturatingCast(from, to, a) => {
            Rvalue::SaturatingCast(map.ty(from), map.ty(to), map.operand(a))
        }
        Rvalue::BitCast(from, to, a) => {
            Rvalue::BitCast(map.ty(from), map.ty(to), map.operand(a))
        }
        Rvalue::RoundingCast(mode, from, to, a) => {
            Rvalue::RoundingCast(mode, map.ty(from), map.ty(to), map.operand(a))
        }
        Rvalue::ChooseBits(format, a) => Rvalue::ChooseBits(format, map.operand(a)),
        Rvalue::Intrinsic(intrinsic, operands) => {
            Rvalue::Intrinsic(intrinsic, map_operands(operands, map, buffer))
        }
        _ => unreachable!(),
    }
}
