// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators that move the bits of a 128-bit integer.

ghost { from Rattle.mir.specs.Meaning use operand_of, unary_op_of };
ghost { from Rattle.x64_backend.specs.Bounds use CanAdd };
ghost { from Rattle.x64_backend.specs.Emits use Emits, EmitsUsing };
ghost { use Rattle.x64_refinement.specs.Internal.Long as spec };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::{Scalar, plus};
use crate::long::{Long, bit, rebased};
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, AluOp, BitsOp, ShiftOp};
use mir::{BinaryOp, IntTy, Mode, Operand, UnaryOp};

pub fn reverse_pair(pass: &mut Codegen<'_>, op: UnaryOp, operand: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. spec.ReversePair plan (unary_op_of op) (operand_of operand)))
    }
{
    pass.load_long(Rdx, Rax, operand)?;
    pass.reverse(op, Rax);
    pass.reverse(op, Rdx);
    Ok(())
}

pub fn long_unary(pass: &mut Codegen<'_>, op: UnaryOp, operand: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.LongUnary plan pass.old.depth (unary_op_of op) (operand_of operand)))
    }
{
    let signed = pass.load_long(Rax, Rdx, operand)?;
    pass.pair_unary(op, Long { signed }, operand)?;
    Ok(())
}

/// The mask's high word takes the bits that its low word left.
pub fn long_deposit(pass: &mut Codegen<'_>, value: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.LongDeposit plan pass.old.depth (operand_of value)))
    }
{
    pass.move_word_by(R8, true, R10);

    pass.load_long(Rax, Rdx, value)?;
    pass.emit(Bits(BitsOp::Popcnt, Rcx, R8));
    pass.long_shift(BinaryOp::Shr(Mode::Strict), Long { signed: false })?;
    pass.move_word_by(R9, true, Rdx);
    pass.emit(Mov(Rax, Reg(R10)));
    Ok(())
}

pub fn long_extract(pass: &mut Codegen<'_>, value: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.LongExtract plan pass.old.depth (operand_of value)))
    }
{
    pass.move_word_by(R8, false, R10);

    pass.word_of(Rax, value, 8)?;
    pass.move_word_by(R9, false, Rax);
    pass.emit(Mov(Rdx, Imm(0)));
    pass.emit(Bits(BitsOp::Popcnt, Rcx, R8));
    pass.long_shift(BinaryOp::Shl(Mode::Strict), Long { signed: false })?;
    pass.emit(Alu(AluOp::Or, Rax, Reg(R10)));
    Ok(())
}

/// Takes 128 bits from four words, after skipping `rcx` bits at the top or the bottom.
pub fn long_funnel(pass: &mut Codegen<'_>, to_the_left: bool, both: Address) -> Result<(), Refusal>
    requires { CanAdd both 16 }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.LongFunnel plan pass.old.depth to_the_left both))
    }
{
    // `rsi` points to the three words that hold them.
    pass.emit(Mov(Rsi, Reg(Rcx)));
    pass.emit(ShiftImm(ShiftOp::Shr, Rsi, 6));
    pass.emit(Alu(AluOp::Xor, Rsi, bit(to_the_left)));
    pass.emit(ShiftImm(ShiftOp::Shl, Rsi, 3));
    pass.emit(Alu(AluOp::Add, Rsi, Reg(Rbp)));

    let three = rebased(both, Rsi);
    let amount = pass.spill(Rcx)?;
    pass.load_pair(plus(three, 8));
    pass.funnel(to_the_left, Scalar::Int(IntTy::U64));
    pass.emit(Mov(Rdi, Reg(Rax)));

    pass.emit(Mov(Rcx, Mem(amount)));
    pass.load_pair(three);
    pass.funnel(to_the_left, Scalar::Int(IntTy::U64));
    pass.emit(Mov(Rdx, Reg(Rdi)));
    Ok(())
}
