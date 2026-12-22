// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes a vector. The lanes go into a buffer first, since the destination may be an operand too.

ghost { from Rattle.assembler.specs.Assembler use ◌▹◌ };
ghost { from Rattle.mir.specs.Meaning use operand_of, vector_op_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Statements.Forms use is_lanewise };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise use EachLane };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::Repr;
use crate::refusal::Refusal;
use crate::vector::buffer::{Buffer, find_buffer, keep_lane, read_buffer};
use crate::vector::lanes::{
    Lanes, end_lanes, lane_repr, next_lane, spare_for, start_lanes, test_mask, vector_in,
};
use crate::vector::masked::{load_active, select};
use crate::vector::picking::{index_in_lane, pick, replace, swizzle};
use crate::vector::scalars::in_lane;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::Width;
use mir::{List, Local, Operand, VectorOp};

pub fn build(pass: &mut Codegen<'_>, local: Local, op: VectorOp<'_>) -> Result<(), Refusal>
    requires { is_lanewise op ≡ true }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.ByLanes plan pass.old.depth local (vector_op_of op)))
    }
{
    spare_for(pass, local)?;
    let lane = lane_repr(pass, local)?;

    let lanes = start_lanes(pass, local)?;
    let buffer = find_buffer(pass, lanes, local)?;
    build_lanes(pass, buffer, lane, op)?;
    read_buffer(pass, buffer, local)?;
    Ok(())
}

fn build_lanes(
    pass: &mut Codegen<'_>,
    buffer: Buffer,
    lane: Repr,
    op: VectorOp<'_>,
) -> Result<(), Refusal>
    requires { is_lanewise op ≡ true }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan. EachLane buffer.lanes.depth (
            spec.LaneCode plan buffer.lanes.depth pass.old.depth
              (repr_from lane)
              (vector_op_of op)
            ▹ spec.KeepLane plan buffer.lanes.depth (repr_from lane)))
    }
{
    let start = pass.fresh_label();
    let to_start = start.label();

    pass.bind_label(start);
    lane_value(pass, buffer.lanes, lane, op)?;
    keep_lane(pass, buffer, lane);
    end_lanes(pass, buffer.lanes, to_start);
    Ok(())
}

/// Leaves the current lane's value in `rdx:rax`.
fn lane_value(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    lane: Repr,
    op: VectorOp<'_>,
) -> Result<(), Refusal>
    requires { is_lanewise op ≡ true }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.LaneCode plan lanes.depth pass.old.depth (repr_from lane) (vector_op_of op)))
    }
{
    match op {
        VectorOp::EachLane(rvalue) => in_lane(pass, lanes, rvalue)?,
        VectorOp::AllOnesIf(test) => {
            in_lane(pass, lanes, test)?;
            pass.emit(ZeroExtend(Rax, Width::Bits8));
            pass.emit(Imul(Rax, Imm(-1)));
            pass.emit(Mov(Rdx, Reg(Rax)));
        }
        VectorOp::LaneIndices => {
            pass.emit(Mov(Rax, Mem(lanes.index)));
            pass.emit(Mov(Rdx, Imm(0)));
        }
        VectorOp::Select(mask, on_true, on_false) => select(pass, lanes, mask, on_true, on_false)?,
        VectorOp::SetLane(source, position, new) => replace(pass, lanes, source, position, new)?,
        VectorOp::ShuffleBy(first, second, indices) => {
            index_in_lane(pass, lanes, indices)?;
            pick(pass, first, second)?;
        }
        VectorOp::Swizzle(block, table, indices) => {
            let entries = vector_in(pass, table)?;
            index_in_lane(pass, lanes, indices)?;
            swizzle(pass, lanes, block, entries)?;
        }
        VectorOp::ToBools(mask) => test_mask(pass, lanes, mask)?,
        VectorOp::MaskedLoad(mask, pointer, fallback) => {
            load_active(pass, lanes, false, mask, pointer, fallback, lane)?
        }
        VectorOp::Gather(mask, pointers, fallback) => {
            load_active(pass, lanes, true, mask, pointers, fallback, lane)?
        }
        _ => unreachable!(),
    }
    Ok(())
}

pub fn shuffle(
    pass: &mut Codegen<'_>,
    local: Local,
    first: Operand,
    second: Operand,
    indices: List<'_, u32>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.ByLanes plan pass.old.depth local
              (Mir.shuffle (operand_of first) (operand_of second) indices)))
    }
{
    spare_for(pass, local)?;
    let lane = lane_repr(pass, local)?;

    let lanes = start_lanes(pass, local)?;
    let buffer = find_buffer(pass, lanes, local)?;
    pick_all(pass, buffer, lane, (first, second), indices)?;
    read_buffer(pass, buffer, local)?;
    Ok(())
}

fn pick_all(
    pass: &mut Codegen<'_>,
    buffer: Buffer,
    lane: Repr,
    sources: (Operand, Operand),
    indices: List<'_, u32>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            spec.PickAll plan buffer.lanes.depth
              (repr_from lane)
              (operand_of sources.0)
              (operand_of sources.1)
              indices))
    }
{
    for index in indices {
        pass.load_word(Rcx, index as u64);
        pick(pass, sources.0, sources.1)?;
        keep_lane(pass, buffer, lane);
        next_lane(pass, buffer.lanes);
    }
    Ok(())
}
