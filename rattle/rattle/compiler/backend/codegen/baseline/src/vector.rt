// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on vectors, a lane at a time or, for bytes, eight.

ghost { from Rattle.mir.specs.Meaning use operand_of, vector_op_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits, EmitsUsing };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Results use OnOk };

mod buffer;
mod eights;
mod lanes;
mod making;
mod masked;
mod picking;
mod scalars;
mod sha256;
pub mod spares;
mod totals;

use crate::codegen::Codegen;
use crate::frame::at;
use crate::refusal::Refusal;
use crate::vector::eights::by_eights;
use crate::vector::lanes::{find_lane, load_index, vector_in};
use crate::vector::making::{build, shuffle};
use crate::vector::masked::store_vector;
use crate::vector::sha256::{sha256_rounds, sha256_schedule};
use crate::vector::totals::{fold, to_bitmask};
use assembler::Register::*;
use mir::{Local, Operand, VectorOp};

pub fn vector_statement(
    pass: &mut Codegen<'_>,
    local: Local,
    op: VectorOp<'_>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.VectorCode plan pass.old.depth local (vector_op_of op)))
    }
{
    if !by_eights(pass, local, &op)? {
        by_lanes(pass, local, op)?;
    }
    Ok(())
}

fn by_lanes(pass: &mut Codegen<'_>, local: Local, op: VectorOp<'_>) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.ByLanes plan pass.old.depth local (vector_op_of op)))
    }
{
    match op {
        VectorOp::GetLane(source, position) => get_lane(pass, local, source, position)?,
        VectorOp::Shuffle(first, second, indices) => shuffle(pass, local, first, second, indices)?,
        VectorOp::Fold(operator, start, source) => fold(pass, local, operator, start, source)?,
        VectorOp::ToBitmask(source) => to_bitmask(pass, local, source)?,
        VectorOp::MaskedStore(mask, pointer, source) => {
            store_vector(pass, false, mask, pointer, source)?
        }
        VectorOp::Scatter(mask, pointers, source) => {
            store_vector(pass, true, mask, pointers, source)?
        }
        VectorOp::FromArray(source) | VectorOp::ToArray(source) | VectorOp::Reinterpret(source) => {
            pass.transmute(local, source)?
        }
        VectorOp::Sha256Rounds(state, words) => sha256_rounds(pass, local, state, words)?,
        VectorOp::Sha256Schedule(words) => sha256_schedule(pass, local, words)?,
        other => build(pass, local, other)?,
    }
    Ok(())
}

fn get_lane(
    pass: &mut Codegen<'_>,
    local: Local,
    source: Operand,
    position: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            spec.ByLanes plan 0 local (Mir.get_lane (operand_of source) (operand_of position))))
    }
{
    let from = vector_in(pass, source)?;

    load_index(pass, position)?;
    find_lane(pass, from)?;
    pass.read(local, at(Rsi, 0))?;
    Ok(())
}
