// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two float operators that aren't one SSE instruction.

ghost { from Rattle.assembler.specs.Assembler use AddsAtMost, Appends, Is, Meets, ◌▹◌ };
ghost { from Rattle.assembler.specs.Labels use IsMade, IsOpen, SettlesWithin, open_labels };
ghost {
  from Rattle.assembler.types use
    instruction-Instruction as Instruction, instruction-Register as Register
};
ghost { from Rattle.mir.specs.Meaning use format_of, operand_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Emits };
ghost { from Rattle.x64_backend.specs.Labels use Ends, Leaves };
ghost { from Rattle.x64_backend.specs.Meaning use scalar_from };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use JumpWhen, LoadScalar };
ghost { from Rattle.x64_refinement.specs.Internal.Memory.Routines use RemainderRoutine };
ghost { use Rattle.x64_refinement.specs.Internal.Number.Float as spec };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::Scalar;
use crate::number::float::{patterns, precision};
use crate::refusal::Refusal;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::Xmm::{Xmm0, Xmm1, Xmm2};
use assembler::{
    AluOp, Assembler, Condition, FloatOp, Instruction, Label, Register, RelativeOp, Source,
    Unbound, Xmm,
};
use mir::{Format, Operand};
use object::Code;

impl<'a> Codegen<'a> {
    /// Leaves `a * b + c` in `rax`, rounded once.
    pub fn mul_add(
        &mut self,
        scalar: Scalar,
        a: Operand,
        b: Operand,
        c: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.FusedMulAdd plan
                  (scalar_from scalar)
                  (operand_of a)
                  (operand_of b)
                  (operand_of c)))
        }
    {
        let Scalar::Float(format) = scalar else {
            return Err(Refusal::IllTyped);
        };

        self.load_float(Xmm1, a)?;
        self.load_float(Xmm2, b)?;
        self.load_float(Xmm0, c)?;

        self.emit(MulAdd(precision(format), Xmm0, Xmm1, Xmm2));
        self.emit(FromXmm(precision(format), Rax, Xmm0));
        Ok(())
    }

    fn load_float(&mut self, to: Xmm, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                LoadScalar plan Register.Rax (operand_of operand)
                ▹ Is (Instruction.ToXmm to Register.Rax)))
        }
    {
        self.load_scalar(Rax, operand)?;
        self.emit(ToXmm(to, Rax));
        Ok(())
    }
}

/// Leaves the remainder of `rax` by `rcx` in `rax`.
pub fn float_remainder(pass: &mut Codegen<'_>, format: Format)
    ensures { Adds pass.old pass.new (spec.FloatRemainder (format_of format)) }
{
    divide(&mut pass.asm, format);
}

/// The code of `Runtime::Remainder`, which divides the bits in `rdi` by those in `rsi`. They are
/// a narrow float's if `rdx` is zero. It changes `r8`, `xmm0` and `xmm1` too.
pub fn remainder_routine() -> Code
    ensures { Meets result RemainderRoutine }
{
    let mut asm = Assembler::new();
    let narrow = asm.new_label();
    let to_narrow = narrow.label();

    asm.emit(Mov(Rax, Reg(Rdi)));
    asm.emit(Mov(Rcx, Reg(Rsi)));
    jump_if(&mut asm, Rdx, Equal, Imm(0), to_narrow);
    divide(&mut asm, Format::Binary64);
    asm.emit(Ret);

    asm.bind(narrow);
    divide(&mut asm, Format::Binary32);
    asm.emit(Ret);

    asm.finish_short()
}

/// Every step of the long division is exact. It doubles the divisor, undoes a doubling, or
/// subtracts two numbers within a factor of two of each other. Without their signs, floats are
/// ordered as their bits are.
fn divide(asm: &mut Assembler, format: Format)
    ensures appends { Appends asm.old asm.new (spec.FloatRemainder (format_of format)) }
    ensures settles { SettlesWithin asm.old asm.new 750 }
{
    let double = asm.new_label();
    let subtract = asm.new_label();
    let halve = asm.new_label();
    let done = asm.new_label();
    let to_done = done.label();

    split_signs(asm, format);
    skip_if_invalid(asm, format, to_done);
    long_division(asm, format, double, halve, subtract, to_done);

    asm.bind(done);
    asm.emit(Mov(Rax, Reg(Rsi)));
    asm.emit(Alu(AluOp::Or, Rax, Reg(R8)));
}

/// Clears both signs, and keeps the dividend's in `r8`.
fn split_signs(asm: &mut Assembler, format: Format)
    ensures appends { Appends asm.old asm.new (spec.SplitSigns (format_of format)) }
    ensures settles { SettlesWithin asm.old asm.new 105 }
{
    let sign = patterns(format).sign;

    asm.emit(Mov(R8, Reg(Rax)));
    asm.emit(MovAbs(Rdx, sign));
    asm.emit(Alu(AluOp::And, R8, Reg(Rdx)));
    asm.emit(MovAbs(Rdx, sign - 1));
    asm.emit(Alu(AluOp::And, Rax, Reg(Rdx)));
    asm.emit(Alu(AluOp::And, Rcx, Reg(Rdx)));
}

/// Jumps with a NaN in `rsi` if there is no remainder.
fn skip_if_invalid(asm: &mut Assembler, format: Format, done: Label)
    requires { IsMade asm.old done }
    ensures appends { Appends asm.old asm.new (spec.UnlessInvalid (format_of format) done) }
    ensures settles { SettlesWithin asm.old asm.new 120 }
{
    let bits = patterns(format);

    asm.emit(MovAbs(Rsi, bits.canonical_nan));
    asm.emit(MovAbs(Rdx, bits.infinity));
    jump_if(asm, Rax, AboveOrEqual, Reg(Rdx), done);
    jump_if(asm, Rcx, Above, Reg(Rdx), done);
    jump_if(asm, Rcx, Equal, Imm(0), done);
}

/// `rsi` is what is left, `rcx` is the divisor and `rdi` is its multiple.
fn long_division(
    asm: &mut Assembler,
    format: Format,
    double: Unbound,
    halve: Unbound,
    subtract: Unbound,
    done: Label,
)
    requires made {
        (double < subtract) × (subtract < halve) × (halve < done) × IsMade asm.old done
    }
    requires open {
        (rest : _) × (open_labels asm.old.labels ≡ done ∷ halve ∷ subtract ∷ double ∷ rest)
    }
    ensures appends {
        Appends asm.old asm.new (spec.LongDivision (format_of format) double halve subtract done)
    }
    ensures labels {
        (rest : _)
        → open_labels asm.old.labels ≡ done ∷ halve ∷ subtract ∷ double ∷ rest
        → Leaves asm.old asm.new (done ∷ rest)
    }
    ensures size { AddsAtMost asm.old asm.new 400 }
{
    asm.emit(Mov(Rsi, Reg(Rax)));
    asm.emit(Mov(Rax, Reg(Rcx)));
    doubling(asm, format, double);

    asm.emit(MovAbs(Rdx, patterns(format).half));
    asm.jump(RelativeOp::Jump, subtract.label());
    halving(asm, format, halve, subtract, done);
}

fn doubling(asm: &mut Assembler, format: Format, start: Unbound)
    requires { IsOpen asm.old start × IsMade asm.old start }
    ensures appends { Appends asm.old asm.new (spec.Doubling (format_of format) start) }
    ensures labels { Ends asm.old asm.new start }
    ensures size { AddsAtMost asm.old asm.new 105 }
{
    let to_start = start.label();
    asm.bind(start);
    asm.emit(Mov(Rdi, Reg(Rax)));
    apply(asm, FloatOp::Add, format, Rax, Rax);
    jump_if(asm, Rax, BelowOrEqual, Reg(Rsi), to_start);
}

fn halving(asm: &mut Assembler, format: Format, halve: Unbound, subtract: Unbound, done: Label)
    requires made { (subtract < halve) × (halve < done) × IsMade asm.old done }
    requires open { (rest : _) × (open_labels asm.old.labels ≡ done ∷ halve ∷ subtract ∷ rest) }
    ensures appends {
        Appends asm.old asm.new (spec.Halving (format_of format) halve subtract done)
    }
    ensures labels {
        (rest : _)
        → open_labels asm.old.labels ≡ done ∷ halve ∷ subtract ∷ rest
        → Leaves asm.old asm.new (done ∷ rest)
    }
    ensures size { AddsAtMost asm.old asm.new 200 }
{
    let to_halve = halve.label();
    asm.bind(halve);
    jump_if(asm, Rdi, Equal, Reg(Rcx), done);
    apply(asm, FloatOp::Mul, format, Rdi, Rdx);

    asm.bind(subtract);
    jump_if(asm, Rsi, Below, Reg(Rdi), to_halve);
    apply(asm, FloatOp::Sub, format, Rsi, Rdi);
    asm.jump(RelativeOp::Jump, to_halve);
}

fn apply(asm: &mut Assembler, op: FloatOp, format: Format, left: Register, right: Register)
    ensures appends { Appends asm.old asm.new (spec.ApplyFloat (format_of format) op left right) }
    ensures settles { SettlesWithin asm.old asm.new 60 }
{
    asm.emit(ToXmm(Xmm0, left));
    asm.emit(ToXmm(Xmm1, right));
    asm.emit(Float(op, precision(format), Xmm0, Xmm1));
    asm.emit(FromXmm(precision(format), left, Xmm0));
}

fn jump_if(asm: &mut Assembler, left: Register, condition: Condition, right: Source, label: Label)
    requires { IsMade asm.old label }
    ensures appends { Appends asm.old asm.new (JumpWhen left condition right label) }
    ensures settles { SettlesWithin asm.old asm.new 30 }
{
    asm.emit(Alu(AluOp::Cmp, left, right));
    asm.jump(RelativeOp::JumpIf(condition), label);
}
