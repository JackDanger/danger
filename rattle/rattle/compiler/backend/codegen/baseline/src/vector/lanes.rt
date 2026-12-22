// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over a vector's lanes, and one lane of an operand. The number of lanes can be generic.
//!
//! A lane that the code for scalars works on goes into its vector's spare.

ghost { from Rattle.assembler.specs.Assembler use ◌▹◌ };
ghost { from Rattle.assembler.specs.Labels use IsMade };
ghost {
  from Rattle.assembler.types use
    instruction-Condition as Condition, instruction-Register as Register,
    instruction-Source as Source
};
ghost { from Rattle.mir.specs.Meaning use mask_of, operand_of };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost { from Rattle.x64_backend.specs.Bounds use CanAdd };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use JumpWhen };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, spare_of };
ghost { from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanes use IsVector };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise as spec };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, at};
use crate::long::values::is_long;
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, AluOp, Condition, Label, Register, ShiftOp, Source, Width};
use mir::{Local, Mask, Operand};

/// The words of a loop over lanes.
#[derive(Clone, Copy)]
pub struct Lanes {
    /// The depth that the words come after.
    pub depth: u32,
    pub count: Address,
    pub index: Address,
    pub ghost has_count: { count ≡ spec.count_at depth },
    pub ghost has_index: { index ≡ spec.index_at depth },
}

/// The base-two logarithm of a lane's size.
pub fn log_size(lane: Repr) -> u8
    ensures { result ≡ spec.log_size (repr_from lane) }
{
    match lane {
        Repr::Scalar(scalar) => match scalar.width() {
            Width::Bits8 => 0,
            Width::Bits16 => 1,
            Width::Bits32 => 2,
            Width::Bits64 => 3,
        },
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => 4,
    }
}

fn top_bit(lane: Repr) -> u64
    ensures { result ≡ 8 * 2 ^ spec.log_size (repr_from lane) - 1 }
{
    match lane {
        Repr::Scalar(scalar) => match scalar.width() {
            Width::Bits8 => 7,
            Width::Bits16 => 15,
            Width::Bits32 => 31,
            Width::Bits64 => 63,
        },
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => 127,
    }
}

/// Loads a lane's bytes into `rdx:rax`.
pub fn load_bytes(pass: &mut Codegen<'_>, lane: Repr, from: Address)
    requires { CanAdd from 8 }
    ensures { Adds pass.old pass.new (spec.LoadBytes (repr_from lane) from) }
{
    match lane {
        Repr::Scalar(scalar) => pass.emit(Load(Rax, scalar.width(), from)),
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => pass.load_pair(from),
    }
}

pub fn store_bytes(pass: &mut Codegen<'_>, lane: Repr, to: Address)
    requires { CanAdd to 8 }
    ensures { Adds pass.old pass.new (spec.StoreBytes (repr_from lane) to) }
{
    match lane {
        Repr::Scalar(scalar) => pass.emit(Store(scalar.width(), to, Rax)),
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => pass.store_pair(to),
    }
}

/// The local of an operand that has to be a vector.
pub fn vector_in(pass: &Codegen<'_>, operand: Operand) -> Result<Local, Refusal>
    ensures local { IfOk result λ it. operand ≡ Operand.Copy it }
    ensures vector { IfOk result λ it. (plan : Plan) → Agrees plan pass.now → IsVector plan it }
{
    let Operand::Copy(local) = operand else {
        return Err(Refusal::IllTyped);
    };
    spare_for(pass, local)?;
    Ok(local)
}

/// There is no code for lanes of a generic type.
pub fn spare_for(pass: &Codegen<'_>, vector: Local) -> Result<Local, Refusal>
    ensures {
        IfOk result λ it.
          (plan : Plan) → Agrees plan pass.now → (it ≡ spare_of plan vector) × IsVector plan vector
    }
{
    let Some(spare) = pass.frame.spare_of(vector) else {
        let Repr::Open(_) = pass.local_home(vector)?.repr else {
            return Err(Refusal::IllTyped);
        };
        pass.unproved()?;
        return Err(Refusal::Unsupported);
    };
    Ok(spare)
}

pub fn lane_repr(pass: &Codegen<'_>, vector: Local) -> Result<Repr, Refusal>
    ensures {
        IfOk result
          λ it. (plan : Plan) → Agrees plan pass.now → repr_from it ≡ spec.lane_repr plan vector
    }
{
    Ok(pass.local_home(spare_for(pass, vector)?)?.repr)
}

/// Leaves the number of lanes in `rax`.
pub fn count_lanes(pass: &mut Codegen<'_>, vector: Local) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.CountLanes plan vector)) }
{
    let whole = pass.local_home(vector)?.repr;
    let lane = lane_repr(pass, vector)?;

    pass.load_size(Rax, whole)?;
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, log_size(lane)));
    Ok(())
}

pub fn start_lanes(pass: &mut Codegen<'_>, vector: Local) -> Result<Lanes, Refusal>
    ensures emits {
        OnOk result
          (EmitsUsing pass.old pass.new (λ plan. spec.StartLanes plan pass.old.depth vector))
    }
    ensures start {
        IfOk result λ it. (plan : Plan) → Agrees plan pass.old → it.depth ≡ pass.old.depth
    }
    ensures depth { IfOk result λ it. pass.new.depth ≡ spec.lanes_depth it.depth }
{
    count_lanes(pass, vector)?;

    let depth = pass.depth;
    let count = pass.spill(Rax)?;
    pass.emit(Mov(Rax, Imm(0)));
    let index = pass.spill(Rax)?;
    Ok(Lanes {
        depth,
        count,
        index,
    })
}

pub fn next_lane(pass: &mut Codegen<'_>, lanes: Lanes)
    ensures { Adds pass.old pass.new (spec.NextLane lanes.depth) }
{
    pass.emit(Mov(Rax, Mem(lanes.index)));
    pass.emit(Alu(AluOp::Add, Rax, Imm(1)));
    pass.store(lanes.index, Rax);
}

/// Goes back to the start, unless this was the last lane.
pub fn end_lanes(pass: &mut Codegen<'_>, lanes: Lanes, start: Label)
    requires { IsMade pass.old.asm start }
    ensures {
        Adds pass.old pass.new (
          spec.NextLane lanes.depth
          ▹ JumpWhen Register.Rax Condition.Below (Source.Mem (spec.count_at lanes.depth)) start)
    }
{
    next_lane(pass, lanes);
    pass.jump_if(Rax, Condition::Below, Mem(lanes.count), start);
}

/// Leaves the address of lane `rcx` in `rsi`.
pub fn find_lane(pass: &mut Codegen<'_>, vector: Local) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.FindLane plan vector)) }
{
    let lane = lane_repr(pass, vector)?;

    let start = pass.local_bytes(Rsi, vector)?;
    pass.load_address(Rsi, start);
    pass.emit(ShiftImm(ShiftOp::Shl, Rcx, log_size(lane)));
    pass.emit(Alu(AluOp::Add, Rsi, Reg(Rcx)));
    Ok(())
}

/// Leaves lane `rcx` in `rdx:rax`.
pub fn load_lane(pass: &mut Codegen<'_>, vector: Local) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.LoadLane plan vector)) }
{
    let lane = lane_repr(pass, vector)?;

    find_lane(pass, vector)?;
    load_bytes(pass, lane, at(Rsi, 0));
    Ok(())
}

/// Whether it stands for itself in every lane.
fn is_plain(pass: &Codegen<'_>, operand: Operand) -> Result<bool, Refusal>
    ensures {
        IfOk result
          λ it. (plan : Plan) → Agrees plan pass.now → it ≡ spec.is_plain plan (operand_of operand)
    }
{
    let repr = pass.operand_repr(operand)?;

    match repr {
        Repr::Scalar(_) => Ok(true),
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => Ok(is_long(pass, repr)),
    }
}

pub fn load_plain(pass: &mut Codegen<'_>, operand: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.LoadPlain plan (operand_of operand)))
    }
{
    if is_long(pass, pass.operand_repr(operand)?) {
        pass.load_long(Rax, Rdx, operand)?;
    } else {
        pass.load_scalar(Rax, operand)?;
    }
    Ok(())
}

/// Loads an integer that isn't negative into `rcx`, stopping at the largest word.
pub fn load_index(pass: &mut Codegen<'_>, index: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.LoadIndex plan (operand_of index)))
    }
{
    pass.load_long(Rcx, Rdx, index)?;
    pass.emit(Mov(Rax, Imm(-1)));
    pass.emit(Alu(AluOp::Cmp, Rdx, Imm(0)));
    pass.emit(Cmov(Condition::NotEqual, Rcx, Rax));
    Ok(())
}

/// Leaves bit `rcx` of an integer in `rax`.
fn test_bit(pass: &mut Codegen<'_>, integer: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.TestBit plan (operand_of integer)))
    }
{
    pass.load_long(Rax, Rdx, integer)?;
    pass.emit(Alu(AluOp::Cmp, Rcx, Imm(64)));
    pass.emit(Cmov(Condition::AboveOrEqual, Rax, Rdx));
    pass.emit(Shift(ShiftOp::Shr, Rax));
    pass.emit(Alu(AluOp::And, Rax, Imm(1)));
    Ok(())
}

/// Puts a vector's current lane in its spare, and gives the operand that stands for the lane.
pub fn fetch(pass: &mut Codegen<'_>, lanes: Lanes, operand: Operand) -> Result<Operand, Refusal>
    ensures emits {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.Fetch plan lanes.depth (operand_of operand)))
    }
    ensures lane {
        IfOk result λ it. (plan : Plan)
          → Agrees plan pass.old
          → operand_of it ≡ spec.in_lane plan (operand_of operand)
    }
{
    if is_plain(pass, operand)? {
        return Ok(operand);
    }

    let vector = vector_in(pass, operand)?;
    let spare = spare_for(pass, vector)?;

    pass.emit(Mov(Rcx, Mem(lanes.index)));
    find_lane(pass, vector)?;
    pass.read(spare, at(Rsi, 0))?;
    Ok(Operand::Copy(spare))
}

/// Leaves an operand's current lane in `rdx:rax`.
pub fn lane_of(pass: &mut Codegen<'_>, lanes: Lanes, operand: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.LaneOf plan lanes.depth (operand_of operand)))
    }
{
    if is_plain(pass, operand)? {
        load_plain(pass, operand)?;
        return Ok(());
    }

    let vector = vector_in(pass, operand)?;

    pass.emit(Mov(Rcx, Mem(lanes.index)));
    load_lane(pass, vector)?;
    Ok(())
}

/// Leaves 1 in `rax` if the current lane is active, and otherwise 0.
pub fn test_mask(pass: &mut Codegen<'_>, lanes: Lanes, mask: Mask) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.TestMask plan lanes.depth (mask_of mask)))
    }
{
    match mask {
        Mask::TrueLanes(source) => {
            let lane = fetch(pass, lanes, source)?;
            pass.load_scalar(Rax, lane)?;
        }
        Mask::TopBits(source) => {
            let lane = fetch(pass, lanes, source)?;
            pass.load_word(Rcx, top_bit(pass.operand_repr(lane)?));
            test_bit(pass, lane)?;
        }
        Mask::SetBits(bits) => {
            pass.emit(Mov(Rcx, Mem(lanes.index)));
            test_bit(pass, bits)?;
        }
        Mask::FirstLanes(count) => {
            load_index(pass, count)?;
            pass.emit(Mov(Rax, Reg(Rcx)));
            pass.compare(Condition::Above, Mem(lanes.index));
        }
    }
    Ok(())
}
