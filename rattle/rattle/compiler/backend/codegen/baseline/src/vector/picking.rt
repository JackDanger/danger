// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes that are chosen by an index.

ghost { from Rattle.mir.specs.Meaning use operand_of, option_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use unit_repr };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.Option use none, some };

use crate::codegen::Codegen;
use crate::refusal::Refusal;
use crate::vector::lanes::{
    Lanes, count_lanes, fetch, lane_of, load_index, load_lane, load_plain, vector_in,
};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{AluOp, Condition, ShiftOp};
use mir::{Local, Operand};

/// Loads the current lane's index into `rcx`.
pub fn index_in_lane(pass: &mut Codegen<'_>, lanes: Lanes, indices: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.IndexInLane plan lanes.depth (operand_of indices)))
    }
{
    let index = fetch(pass, lanes, indices)?;
    load_index(pass, index)?;
    Ok(())
}

/// Loads lane `rcx` of one vector followed by another.
pub fn pick(pass: &mut Codegen<'_>, first: Operand, second: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.Pick plan (operand_of first) (operand_of second)))
    }
{
    let front = vector_in(pass, first)?;
    let back = vector_in(pass, second)?;

    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    count_lanes(pass, front)?;
    pass.jump_if(Rcx, Condition::AboveOrEqual, Reg(Rax), to_otherwise);
    load_lane(pass, front)?;
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    pass.emit(Alu(AluOp::Sub, Rcx, Reg(Rax)));
    load_lane(pass, back)?;
    pass.bind_label(done);
    Ok(())
}

/// Loads the new value in one lane, and the old one in the others.
pub fn replace(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    source: Operand,
    position: Operand,
    new: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan.
            spec.LaneCode plan lanes.depth 0 unit_repr
              (Mir.set_lane (operand_of source) (operand_of position) (operand_of new))))
    }
{
    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    load_index(pass, position)?;
    pass.jump_if(Rcx, Condition::NotEqual, Mem(lanes.index), to_otherwise);
    load_plain(pass, new)?;
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    lane_of(pass, lanes, source)?;
    pass.bind_label(done);
    Ok(())
}

/// Loads lane `rcx` of the table, or of the current block of it. Past the end, it loads zero.
pub fn swizzle(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    block: Option<u32>,
    table: Local,
) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.Swizzle plan lanes.depth (option_of block) table))
    }
{
    match block {
        Some(size) => look_up_in_block(pass, lanes, size, table)?,
        None => look_up(pass, lanes, table)?,
    }
    Ok(())
}

fn look_up(pass: &mut Codegen<'_>, lanes: Lanes, table: Local) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.Swizzle plan lanes.depth none table))
    }
{
    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    count_lanes(pass, table)?;
    pass.jump_if(Rcx, Condition::AboveOrEqual, Reg(Rax), to_otherwise);
    load_lane(pass, table)?;
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    pass.emit(Mov(Rax, Imm(0)));
    pass.emit(Mov(Rdx, Imm(0)));
    pass.bind_label(done);
    Ok(())
}

fn look_up_in_block(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    size: u32,
    table: Local,
) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.Swizzle plan lanes.depth (some size) table))
    }
{
    let log = logarithm(size)?;

    let otherwise = pass.fresh_label();
    let to_otherwise = otherwise.label();
    let done = pass.fresh_label();
    let to_done = done.label();

    pass.load_word(Rax, size as u64);
    pass.jump_if(Rcx, Condition::AboveOrEqual, Reg(Rax), to_otherwise);
    in_block(pass, lanes, log);
    load_lane(pass, table)?;
    pass.jump_to(to_done);

    pass.bind_label(otherwise);
    pass.emit(Mov(Rax, Imm(0)));
    pass.emit(Mov(Rdx, Imm(0)));
    pass.bind_label(done);
    Ok(())
}

/// A block's size divides a power of two, so it is one.
fn logarithm(size: u32) -> Result<u8, Refusal>
    ensures { IfOk result λ it. (it < 32) × (size ≡ 2 ^ it) }
{
    let mut power: u64 = 1;
    for log in 0..32 {
        if power == size as u64 {
            return Ok(log);
        }
        power *= 2;
    }
    Err(Refusal::IllTyped)
}

/// Adds the first lane of the current block to `rcx`.
fn in_block(pass: &mut Codegen<'_>, lanes: Lanes, log: u8)
    ensures { Emits pass.old pass.new (λ plan. spec.InBlock plan lanes.depth log) }
{
    pass.emit(Mov(Rax, Mem(lanes.index)));
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, log));
    pass.emit(ShiftImm(ShiftOp::Shl, Rax, log));
    pass.emit(Alu(AluOp::Add, Rcx, Reg(Rax)));
}
