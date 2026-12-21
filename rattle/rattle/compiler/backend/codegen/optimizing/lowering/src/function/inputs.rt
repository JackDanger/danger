// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operands that an operation on vectors reads.

ghost { from Rattle.to_mid.specs.Internal.Inputs use inputs_in, lane_inputs, mask_input };

use mir::{Local, Mask, Operand, Rvalue, VectorOp};

/// Always three: the first is repeated, or else the target stands in.
pub(crate) type Inputs = (Operand, Operand, Operand);

pub(crate) fn of_mask(mask: Mask) -> Operand
    ensures { result ≡ mask_input mask }
{
    match mask {
        Mask::TrueLanes(source)
        | Mask::TopBits(source)
        | Mask::SetBits(source)
        | Mask::FirstLanes(source) => source,
    }
}

/// An intrinsic's are left out.
fn of_lanes(target: Local, rvalue: &Rvalue<'_>) -> Inputs
    ensures { [ result.0, result.1, result.2 ] ≡ lane_inputs target rvalue.now }
{
    let own = Operand::Copy(target);
    match rvalue {
        Rvalue::Operand(a)
        | Rvalue::Unary(_, _, a)
        | Rvalue::Cast(_, _, a)
        | Rvalue::TruncatingCast(_, _, a)
        | Rvalue::SaturatingCast(_, _, a)
        | Rvalue::RoundingCast(_, _, _, a)
        | Rvalue::BitCast(_, _, a)
        | Rvalue::ChooseBits(_, a) => (*a, *a, *a),
        Rvalue::Binary(_, _, a, b) => (*a, *b, *a),
        Rvalue::MulAdd(_, _, a, b, c) => (*a, *b, *c),
        _ => (own, own, own),
    }
}

pub(crate) fn of_vector(target: Local, operation: &VectorOp<'_>) -> Inputs
    ensures { [ result.0, result.1, result.2 ] ≡ inputs_in target operation.now }
{
    let own = Operand::Copy(target);
    match operation {
        VectorOp::EachLane(rvalue) | VectorOp::AllOnesIf(rvalue) => of_lanes(target, rvalue),
        VectorOp::LaneIndices => (own, own, own),
        VectorOp::ToBools(mask) => (of_mask(*mask), of_mask(*mask), of_mask(*mask)),
        VectorOp::ToBitmask(a)
        | VectorOp::FromArray(a)
        | VectorOp::ToArray(a)
        | VectorOp::Reinterpret(a)
        | VectorOp::Sha256Schedule(a) => (*a, *a, *a),
        VectorOp::Fold(_, a, b)
        | VectorOp::GetLane(a, b)
        | VectorOp::Shuffle(a, b, _)
        | VectorOp::Swizzle(_, a, b)
        | VectorOp::Sha256Rounds(a, b) => (*a, *b, *a),
        VectorOp::SetLane(a, b, c) | VectorOp::ShuffleBy(a, b, c) => (*a, *b, *c),
        VectorOp::Select(mask, a, b)
        | VectorOp::MaskedLoad(mask, a, b)
        | VectorOp::Gather(mask, a, b)
        | VectorOp::MaskedStore(mask, a, b)
        | VectorOp::Scatter(mask, a, b) => (of_mask(*mask), *a, *b),
    }
}
