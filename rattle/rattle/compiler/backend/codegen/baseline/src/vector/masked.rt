// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes that a mask chooses between, and lanes in memory.

ghost { from Rattle.mir.specs.Meaning use mask_of, operand_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_backend.specs.Statements.Vectors use StoreActive };
ghost { from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise use EachLane, LaneOf };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, at};
use crate::refusal::Refusal;
use crate::vector::buffer::{Buffer, find_buffer, in_buffer};
use crate::vector::lanes::{
    Lanes, end_lanes, fetch, lane_of, lane_repr, load_bytes, log_size, start_lanes, store_bytes,
    test_mask, vector_in,
};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{AluOp, Condition, Register, ShiftOp};
use mir::{Mask, Operand};

pub fn select(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    mask: Mask,
    on_true: Operand,
    on_false: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            spec.IfActive plan lanes.depth
              (mask_of mask)
              (LaneOf plan lanes.depth (operand_of on_true))
              (LaneOf plan lanes.depth (operand_of on_false))))
    }
{
    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    test_mask(pass, lanes, mask)?;
    pass.jump_if(Rax, Condition::Equal, Imm(0), to_otherwise);
    lane_of(pass, lanes, on_true)?;
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    lane_of(pass, lanes, on_false)?;
    pass.bind_label(done);
    Ok(())
}

/// A scattered vector has a pointer for each lane. Any other has one to its first lane.
pub fn load_active(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    is_scattered: bool,
    mask: Mask,
    pointer: Operand,
    fallback: Operand,
    lane: Repr,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            spec.Loads plan lanes.depth is_scattered
              (mask_of mask)
              (operand_of pointer)
              (operand_of fallback)
              (repr_from lane)))
    }
{
    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    test_mask(pass, lanes, mask)?;
    pass.jump_if(Rax, Condition::Equal, Imm(0), to_otherwise);
    lane_pointer(pass, lanes, Rsi, is_scattered, pointer, lane)?;
    load_bytes(pass, lane, at(Rsi, 0));
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    lane_of(pass, lanes, fallback)?;
    pass.bind_label(done);
    Ok(())
}

/// Leaves the address of the current lane in memory in a register.
fn lane_pointer(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    to: Register,
    is_scattered: bool,
    pointer: Operand,
    lane: Repr,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            spec.LanePointer plan lanes.depth to is_scattered
              (operand_of pointer)
              (repr_from lane)))
    }
{
    if is_scattered {
        let own = fetch(pass, lanes, pointer)?;
        pass.load_scalar(to, own)?;
    } else {
        pass.load_scalar(to, pointer)?;
        pass.emit(Mov(Rcx, Mem(lanes.index)));
        pass.emit(ShiftImm(ShiftOp::Shl, Rcx, log_size(lane)));
        pass.emit(Alu(AluOp::Add, to, Reg(Rcx)));
    }
    Ok(())
}

/// The lanes come from a copy, whose NaNs keep their bits while the loop runs.
pub fn store_vector(
    pass: &mut Codegen<'_>,
    is_scattered: bool,
    mask: Mask,
    pointer: Operand,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.Stores plan pass.old.depth is_scattered
              (mask_of mask)
              (operand_of pointer)
              (operand_of source)))
    }
{
    let from = vector_in(pass, source)?;
    let lane = lane_repr(pass, from)?;

    let lanes = start_lanes(pass, from)?;
    let buffer = find_buffer(pass, lanes, from)?;
    pass.emit(Mov(Rdi, Mem(buffer.word)));
    pass.write(at(Rdi, 0), source)?;
    store_lanes(pass, buffer, is_scattered, mask, pointer, lane)?;
    Ok(())
}

fn store_lanes(
    pass: &mut Codegen<'_>,
    buffer: Buffer,
    is_scattered: bool,
    mask: Mask,
    pointer: Operand,
    lane: Repr,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan. EachLane buffer.lanes.depth (
            StoreActive plan buffer.lanes.depth is_scattered
              (mask_of mask)
              (operand_of pointer)
              (repr_from lane))))
    }
{
    let start = pass.fresh_label();
    let to_start = start.label();

    pass.bind_label(start);
    store_active(pass, buffer, is_scattered, mask, pointer, lane)?;
    end_lanes(pass, buffer.lanes, to_start);
    Ok(())
}

fn store_active(
    pass: &mut Codegen<'_>,
    buffer: Buffer,
    is_scattered: bool,
    mask: Mask,
    pointer: Operand,
    lane: Repr,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            StoreActive plan buffer.lanes.depth is_scattered
              (mask_of mask)
              (operand_of pointer)
              (repr_from lane)))
    }
{
    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    test_mask(pass, buffer.lanes, mask)?;
    pass.jump_if(Rax, Condition::Equal, Imm(0), to_otherwise);
    lane_pointer(pass, buffer.lanes, Rdi, is_scattered, pointer, lane)?;
    in_buffer(pass, Rsi, buffer, lane);
    load_bytes(pass, lane, at(Rsi, 0));
    store_bytes(pass, lane, at(Rdi, 0));
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    pass.bind_label(done);
    Ok(())
}
