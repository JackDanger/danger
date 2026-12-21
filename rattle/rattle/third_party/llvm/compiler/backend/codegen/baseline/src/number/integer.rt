//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The less common operators on integers of up to 64 bits.
//!
//! The left operand and the result are in `rax`. Arithmetic that can overflow is done exactly, in
//! `rdx:rax`, and then narrowed.

ghost { from Rattle.assembler.specs.Assembler use When, ◌▹◌ };
ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.mir.specs.Meaning use binary_op_of, mode_of, operand_of, unary_op_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Emits };
ghost { from Rattle.x64_backend.specs.Meaning use scalar_from };
ghost { from Rattle.x64_refinement.specs.Internal.Call use WordOf };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use small };
ghost { use Rattle.x64_refinement.specs.Internal.Number.Integer as spec };
ghost {
  from Rattle.x64_refinement.specs.Internal.Number.Scalar use
    DivideWithoutOverflow, IntegerOperator, ReplaceMinusOne
};
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::Scalar;
use crate::refusal::Refusal;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, BitsOp, Condition, Register, RelativeOp, ShiftOp, Source, Width};
use mir::{BinaryOp, Mode, Operand, UnaryOp};

impl Scalar {
    pub fn bits(self) -> u8
        ensures range { 8 ≤ result × result ≤ 64 }
        ensures is { result ≡ spec.bits_in (scalar_from self) }
    {
        match self.width() {
            Width::Bits8 => 8,
            Width::Bits16 => 16,
            Width::Bits32 => 32,
            Width::Bits64 => 64,
        }
    }

    pub fn largest(self) -> u64
        ensures { result ≡ spec.largest (scalar_from self) }
    {
        u64::MAX >> (64 - self.bits() + self.is_signed() as u8)
    }

    pub fn smallest(self) -> u64
        ensures { result ≡ spec.smallest (scalar_from self) }
    {
        if self.is_signed() { !self.largest() } else { 0 }
    }
}

pub fn less(signed: bool) -> Condition
    ensures { result ≡ spec.less signed }
{
    if signed { Less } else { Below }
}

impl<'a> Codegen<'a> {
    pub fn integer_unary(&mut self, op: UnaryOp, scalar: Scalar) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Adds self.old self.new (spec.IntegerUnary (unary_op_of op) (scalar_from scalar)))
        }
    {
        let unused = 64 - scalar.bits();

        match op {
            UnaryOp::Abs(mode) => {
                self.sign_of(Rcx, Rax, true);
                self.emit(Alu(AluOp::Or, Rcx, Imm(1)));
                self.exact_product(true);
                self.narrow(mode, scalar, true);
            }

            UnaryOp::LeadingZeros => {
                self.zero_extend(scalar.width());
                self.emit(Bits(BitsOp::Lzcnt, Rax, Rax));
                self.emit(Alu(AluOp::Sub, Rax, Imm(unused as i32)));
            }
            UnaryOp::TrailingZeros => {
                self.mask(AluOp::Or, Rax, unused_bits(scalar));
                self.emit(Bits(BitsOp::Tzcnt, Rax, Rax));
            }
            UnaryOp::CountOnes => {
                self.zero_extend(scalar.width());
                self.emit(Bits(BitsOp::Popcnt, Rax, Rax));
            }

            UnaryOp::SwapBytes | UnaryOp::ReverseBits => self.reverse_in(op, scalar),
            _ => return Err(Refusal::IllTyped),
        }
        Ok(())
    }

    fn reverse_in(&mut self, op: UnaryOp, scalar: Scalar)
        ensures { Adds self.old self.new (spec.ReverseIn (unary_op_of op) (scalar_from scalar)) }
    {
        self.reverse(op, Rax);
        self.emit(ShiftImm(shift_right(scalar.is_signed()), Rax, 64 - scalar.bits()));
    }

    /// Reverses a word's bytes or bits. It uses `rcx` and `rsi`.
    pub fn reverse(&mut self, op: UnaryOp, word: Register)
        ensures { Adds self.old self.new (spec.Reverse (unary_op_of op) word) }
    {
        self.swap_groups(word, 32, 0x0000_0000_FFFF_FFFF);
        self.swap_groups(word, 16, 0x0000_FFFF_0000_FFFF);
        self.swap_groups(word, 8, 0x00FF_00FF_00FF_00FF);

        if let UnaryOp::ReverseBits = op {
            self.swap_groups(word, 4, 0x0F0F_0F0F_0F0F_0F0F);
            self.swap_groups(word, 2, 0x3333_3333_3333_3333);
            self.swap_groups(word, 1, 0x5555_5555_5555_5555);
        }
    }

    fn swap_groups(&mut self, word: Register, bits: u8, low_groups: u64)
        ensures { Adds self.old self.new (spec.SwapGroups word bits low_groups) }
    {
        self.emit(MovAbs(Rsi, low_groups));
        self.emit(Mov(Rcx, Reg(word)));
        self.emit(ShiftImm(ShiftOp::Shr, Rcx, bits));
        self.emit(Alu(AluOp::And, Rcx, Reg(Rsi)));
        self.emit(Alu(AluOp::And, word, Reg(Rsi)));
        self.emit(ShiftImm(ShiftOp::Shl, word, bits));
        self.emit(Alu(AluOp::Or, word, Reg(Rcx)));
    }

    pub fn integer_binary(
        &mut self,
        op: BinaryOp,
        scalar: Scalar,
        right: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                WordOf plan Register.Rcx (operand_of right) 0
                ▹ IntegerOperator (binary_op_of op) (scalar_from scalar)))
        }
    {
        // A shift's amount may have 128 bits, of which only the low ones count.
        self.word_of(Rcx, right, 0)?;
        self.integer_operator(op, scalar)?;
        Ok(())
    }

    fn integer_operator(&mut self, op: BinaryOp, scalar: Scalar) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ _. IntegerOperator (binary_op_of op) (scalar_from scalar)))
        }
    {
        let signed = scalar.is_signed();

        match op {
            BinaryOp::Add(mode) => {
                self.sign_of(Rdx, Rax, signed);
                self.add_exactly(AluOp::Add, AluOp::Adc, signed);
                self.narrow(mode, scalar, true);
            }
            BinaryOp::Sub(mode) => {
                self.sign_of(Rdx, Rax, signed);
                self.add_exactly(AluOp::Sub, AluOp::Sbb, signed);
                self.narrow(mode, scalar, true);
            }
            BinaryOp::Mul(mode) => {
                self.exact_product(signed);
                self.narrow(mode, scalar, signed);
            }
            BinaryOp::Div(mode) => {
                self.divide_without_overflow(signed);
                self.exact_product(signed);
                self.narrow(mode, scalar, signed);
            }
            BinaryOp::Rem(_) => {
                self.divide_without_overflow(signed);
                self.emit(Mov(Rax, Reg(Rdx)));
            }

            BinaryOp::Min(_) => {
                self.emit(Alu(AluOp::Cmp, Rcx, Reg(Rax)));
                self.emit(Cmov(less(signed), Rax, Rcx));
            }
            BinaryOp::Max(_) => {
                self.emit(Alu(AluOp::Cmp, Rax, Reg(Rcx)));
                self.emit(Cmov(less(signed), Rax, Rcx));
            }
            BinaryOp::ThreeWay => {
                self.emit(Alu(AluOp::Cmp, Rax, Reg(Rcx)));
                self.ordering(signed);
            }

            BinaryOp::BitNand => {
                self.emit(Alu(AluOp::And, Rax, Reg(Rcx)));
                self.unary(UnaryOp::Not, scalar)?;
            }
            _ => {
                self.move_bits(op, scalar)?;
                self.extend(scalar);
            }
        }
        Ok(())
    }

    fn move_bits(&mut self, op: BinaryOp, scalar: Scalar) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Adds self.old self.new (spec.MoveBits (binary_op_of op) (scalar_from scalar)))
        }
    {
        match op {
            BinaryOp::Shl(_) => {
                self.emit(Alu(AluOp::And, Rcx, last_bit(scalar)));
                self.emit(Shift(ShiftOp::Shl, Rax));
            }
            BinaryOp::Shr(_) => {
                self.emit(Alu(AluOp::And, Rcx, last_bit(scalar)));
                self.emit(Shift(shift_right(scalar.is_signed()), Rax));
            }
            BinaryOp::RotateLeft => self.rotate(true, scalar),
            BinaryOp::RotateRight => self.rotate(false, scalar),

            // Bits above the type's own only reach the result's high bits.
            BinaryOp::BitDeposit => move_by_mask(self, true),
            BinaryOp::CarrylessMul => self.carryless_product(),
            BinaryOp::BitExtract => {
                self.zero_extend(scalar.width());
                move_by_mask(self, false);
            }
            _ => return Err(Refusal::IllTyped),
        }
        Ok(())
    }

    fn rotate(&mut self, to_the_left: bool, scalar: Scalar)
        ensures { Adds self.old self.new (spec.Rotate to_the_left (scalar_from scalar)) }
    {
        self.emit(Alu(AluOp::And, Rcx, last_bit(scalar)));
        self.emit(Mov(Rdx, Reg(Rax)));
        self.funnel(to_the_left, scalar);
    }

    /// Shifts `rdx` and `rax` as one number, by `rcx`. The result isn't extended.
    ///
    /// One half moves by the width less `rcx`. That takes two steps, as x86 can't shift by 64.
    pub fn funnel(&mut self, to_the_left: bool, scalar: Scalar)
        ensures { Adds self.old self.new (spec.Funnel to_the_left (scalar_from scalar)) }
    {
        if to_the_left {
            self.funnel_by(scalar, ShiftOp::Shl, Rdx, ShiftOp::Shr, Rax);
        } else {
            self.funnel_by(scalar, ShiftOp::Shr, Rax, ShiftOp::Shl, Rdx);
        }
    }

    fn funnel_by(
        &mut self,
        scalar: Scalar,
        forward: ShiftOp,
        kept: Register,
        back: ShiftOp,
        other: Register,
    )
        ensures {
            Adds self.old self.new (spec.FunnelBy (scalar_from scalar) forward kept back other)
        }
    {
        self.zero_extend(scalar.width());
        self.emit(Shift(forward, kept));
        self.emit(Alu(AluOp::Xor, Rcx, last_bit(scalar)));
        self.emit(ShiftImm(back, other, 1));
        self.emit(Shift(back, other));
        self.emit(Alu(AluOp::Or, Rax, Reg(Rdx)));
    }

    /// Turns a comparison's flags into -1, 0 or 1.
    pub fn ordering(&mut self, signed: bool)
        ensures { Adds self.old self.new (spec.Ordering signed) }
    {
        self.set(NotEqual);
        self.emit(Mov(Rcx, Imm(-1)));
        self.emit(Cmov(less(signed), Rax, Rcx));
    }

    /// Computes the word that extends another.
    pub fn sign_of(&mut self, to: Register, from: Register, signed: bool)
        ensures { Adds self.old self.new (spec.SignOf to from signed) }
    {
        if signed {
            self.emit(Mov(to, Reg(from)));
            self.emit(ShiftImm(ShiftOp::Sar, to, 63));
        } else {
            self.emit(Mov(to, Imm(0)));
        }
    }

    /// Adds `rcx` to `rdx:rax`, or subtracts it.
    pub fn add_exactly(&mut self, low: AluOp, high: AluOp, signed: bool)
        ensures { Adds self.old self.new (spec.AddExactly low high signed) }
    {
        self.sign_of(Rsi, Rcx, signed);
        self.emit(Alu(low, Rax, Reg(Rcx)));
        self.emit(Alu(high, Rdx, Reg(Rsi)));
    }

    /// Leaves `rax * rcx` in `rdx:rax`.
    pub fn exact_product(&mut self, signed: bool)
        ensures { Adds self.old self.new (spec.ExactProduct signed) }
    {
        self.emit(Mov(Rdi, Reg(Rax)));
        self.emit(Mul(Rcx));

        if signed {
            self.take_back_sign(Rdi, Rcx);
            self.take_back_sign(Rcx, Rdi);
        }
    }

    /// A negative factor was read as 2^64 too large.
    fn take_back_sign(&mut self, factor: Register, other: Register)
        ensures { Adds self.old self.new (spec.TakeBackSign factor other) }
    {
        self.sign_of(Rsi, factor, true);
        self.emit(Alu(AluOp::And, Rsi, Reg(other)));
        self.emit(Alu(AluOp::Sub, Rdx, Reg(Rsi)));
    }

    /// The same without carries, a bit at a time. x86-64-v3 has no instruction for it.
    pub fn carryless_product(&mut self)
        ensures { Adds self.old self.new (spec.CarrylessProduct) }
    {
        let start = self.asm.new_label();
        let to_start = start.label();

        self.emit(Mov(Rdi, Reg(Rax)));
        self.emit(Mov(Rax, Imm(0)));
        self.emit(Mov(Rdx, Imm(0)));
        self.emit(Mov(R8, Imm(64)));

        self.asm.bind(start);
        self.emit(Alu(AluOp::Add, Rax, Reg(Rax)));
        self.emit(Alu(AluOp::Adc, Rdx, Reg(Rdx)));
        self.sign_of(Rsi, Rcx, true);
        self.emit(Alu(AluOp::And, Rsi, Reg(Rdi)));
        self.emit(Alu(AluOp::Xor, Rax, Reg(Rsi)));

        self.emit(Alu(AluOp::Add, Rcx, Reg(Rcx)));
        self.emit(Alu(AluOp::Sub, R8, Imm(1)));
        self.jump_if(R8, NotEqual, Imm(0), to_start);
    }

    /// Divides by 1 in place of -1, which could trap. The quotient is then `rax * rcx`.
    fn divide_without_overflow(&mut self, signed: bool)
        ensures { Adds self.old self.new (DivideWithoutOverflow signed) }
    {
        self.emit(Mov(Rsi, Imm(1)));
        self.replace_minus_one(signed);
        self.divide(signed, Reg(Rcx));
        self.emit(Mov(Rcx, Reg(Rsi)));
    }

    fn replace_minus_one(&mut self, signed: bool)
        ensures { Adds self.old self.new (When signed ReplaceMinusOne) }
    {
        if signed {
            self.emit(Mov(Rdi, Reg(Rcx)));
            self.emit(Alu(AluOp::Cmp, Rcx, Imm(-1)));
            self.emit(Cmov(Equal, Rcx, Rsi));
            self.emit(Cmov(Equal, Rsi, Rdi));
        }
    }

    /// Wraps `rdx:rax` into a type, and sets the flags to equal if that kept the number.
    pub fn wrap_and_test(&mut self, scalar: Scalar)
        ensures { Adds self.old self.new (spec.WrapAndTest (scalar_from scalar)) }
    {
        self.emit(Mov(Rdi, Reg(Rax)));
        self.extend(scalar);
        self.sign_of(Rsi, Rax, scalar.is_signed());

        self.emit(Alu(AluOp::Xor, Rdi, Reg(Rax)));
        self.emit(Alu(AluOp::Xor, Rsi, Reg(Rdx)));
        self.emit(Alu(AluOp::Or, Rsi, Reg(Rdi)));
    }

    /// Brings `rdx:rax`, which may be read as signed, into a type's range.
    pub fn narrow(&mut self, mode: Mode, scalar: Scalar, signed: bool)
        ensures { Adds self.old self.new (spec.Narrow (mode_of mode) (scalar_from scalar) signed) }
    {
        let Mode::Saturating = mode else {
            return self.extend(scalar);
        };

        self.load_word(Rcx, scalar.largest());
        self.choose_limit(scalar, signed);
        self.wrap_and_test(scalar);
        self.emit(Cmov(NotEqual, Rax, Rcx));
    }

    fn choose_limit(&mut self, scalar: Scalar, signed: bool)
        ensures { Adds self.old self.new (spec.ChooseLimit (scalar_from scalar) signed) }
    {
        if signed {
            self.load_word(Rsi, scalar.smallest());
            self.emit(Alu(AluOp::Cmp, Rdx, Imm(0)));
            self.emit(Cmov(Less, Rcx, Rsi));
        } else {
            // Keep a large high word from looking like a sign.
            self.emit(Bits(BitsOp::Popcnt, Rdx, Rdx));
        }
    }
}

/// Deposits or extracts the bits of `rax`, one for each bit of the mask in `rcx`.
pub fn move_by_mask(pass: &mut Codegen<'_>, deposits: bool)
    ensures { Adds pass.old pass.new (spec.MoveByMask deposits) }
{
    let start = pass.asm.new_label();
    let to_start = start.label();
    let next = pass.asm.new_label();
    let to_next = next.label();
    let done = pass.asm.new_label();
    let to_done = done.label();

    // `rsi` is the mask's lowest bit, and `rdx` is its place among the packed bits.
    let from = choose(deposits, Rdx, Rsi);
    let to = choose(deposits, Rsi, Rdx);
    pass.emit(Mov(Rdi, Reg(Rax)));
    pass.emit(Mov(Rax, Imm(0)));
    pass.emit(Mov(Rdx, Imm(1)));

    pass.asm.bind(start);
    pass.jump_if(Rcx, Equal, Imm(0), to_done);
    pass.emit(Mov(Rsi, Imm(0)));
    pass.emit(Alu(AluOp::Sub, Rsi, Reg(Rcx)));
    pass.emit(Alu(AluOp::And, Rsi, Reg(Rcx)));
    pass.emit(Alu(AluOp::Xor, Rcx, Reg(Rsi)));

    pass.emit(Mov(R11, Reg(Rdi)));
    pass.emit(Alu(AluOp::And, R11, Reg(from)));
    pass.jump_if(R11, Equal, Imm(0), to_next);
    pass.emit(Alu(AluOp::Or, Rax, Reg(to)));

    pass.asm.bind(next);
    pass.emit(Alu(AluOp::Add, Rdx, Reg(Rdx)));
    pass.asm.jump(RelativeOp::Jump, to_start);
    pass.asm.bind(done);
}

pub fn shift_right(signed: bool) -> ShiftOp
    ensures { result ≡ spec.rightward signed }
{
    if signed { ShiftOp::Sar } else { ShiftOp::Shr }
}

fn last_bit(scalar: Scalar) -> Source
    ensures { result ≡ small (spec.bits_in (scalar_from scalar) - 1) }
{
    Imm((scalar.bits() - 1) as i32)
}

fn unused_bits(scalar: Scalar) -> u64
    ensures { result ≡ 2 ^ 64 - 2 ^ spec.bits_in (scalar_from scalar) }
{
    match scalar.width() {
        Width::Bits8 => 0xFFFF_FFFF_FFFF_FF00,
        Width::Bits16 => 0xFFFF_FFFF_FFFF_0000,
        Width::Bits32 => 0xFFFF_FFFF_0000_0000,
        Width::Bits64 => 0,
    }
}

fn choose(first: bool, a: Register, b: Register) -> Register
    ensures { result ≡ cond first a b }
{
    if first { a } else { b }
}
