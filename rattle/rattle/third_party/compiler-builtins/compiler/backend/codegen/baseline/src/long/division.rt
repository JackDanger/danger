// Modified by Anthropic, 2026-12-14

//! Division of 128-bit integers.

ghost { from Rattle.mir.specs.Meaning use mode_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds };
ghost { use Rattle.x64_refinement.specs.Internal.Long as spec };

use crate::codegen::Codegen;
use crate::long::Long;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, BitsOp, RelativeOp, ShiftOp};
use mir::Mode;

impl<'a> Codegen<'a> {
    pub fn long_quotient(&mut self, mode: Mode, long: Long)
        ensures { Adds self.old self.new (spec.LongQuotient (mode_of mode) long.signed) }
    {
        self.divide_magnitudes(long);
        self.emit(Alu(AluOp::Xor, R10, Reg(R11)));
        self.negate_if(Rax, Rdx, R10);

        if long.signed && matches!(mode, Mode::Saturating) {
            self.saturate_quotient();
        }
    }

    /// Only `MIN / -1` is negative although the signs agree. Adding -1 takes it to `MAX`.
    fn saturate_quotient(&mut self)
        ensures { Adds self.old self.new spec.SaturateQuotient }
    {
        self.sign_of(R8, Rdx, true);
        self.emit(Alu(AluOp::Xor, R10, Imm(-1)));
        self.emit(Alu(AluOp::And, R8, Reg(R10)));
        self.emit(Mov(R9, Reg(R8)));
        self.on_pairs(AluOp::Add, AluOp::Adc);
    }

    pub fn long_remainder(&mut self, long: Long)
        ensures { Adds self.old self.new (spec.LongRemainder long.signed) }
    {
        self.divide_magnitudes(long);
        self.emit(Mov(Rax, Reg(Rsi)));
        self.emit(Mov(Rdx, Reg(Rdi)));
        self.negate_if(Rax, Rdx, R10);
    }

    /// Division of `rdx:rax` by `r9:r8`, without their signs, which go in `r10` and `r11`.
    /// It leaves the quotient in `rdx:rax` and the remainder in `rdi:rsi`.
    fn divide_magnitudes(&mut self, long: Long)
        ensures { Adds self.old self.new (spec.DivideMagnitudes long.signed) }
    {
        self.sign_of(R10, Rdx, long.signed);
        self.sign_of(R11, R9, long.signed);
        self.negate_if(Rax, Rdx, R10);
        self.negate_if(R8, R9, R11);
        divide_naturals(self);
    }

    fn by_one_word(&mut self)
        ensures { Adds self.old self.new spec.ByOneWord }
    {
        self.emit(Mov(Rax, Reg(Rdi)));
        self.emit(Mov(Rdx, Imm(0)));
        self.emit(Div(R8));
        self.emit(Mov(Rdi, Reg(Rax)));
        self.emit(Mov(Rax, Reg(Rsi)));
        self.emit(Div(R8));
        self.emit(Mov(Rsi, Reg(Rdx)));
        self.emit(Mov(Rdx, Reg(Rdi)));
        self.emit(Mov(Rdi, Imm(0)));
    }

    /// Takes `rcx` from 63.
    fn flip_count(&mut self)
        ensures { Adds self.old self.new spec.FlipCount }
    {
        self.emit(Mov(Rdx, Imm(63)));
        self.emit(Alu(AluOp::Sub, Rdx, Reg(Rcx)));
        self.emit(Mov(Rcx, Reg(Rdx)));
    }

    /// Puts the divisor's top 64 bits in `r9`. There are `rcx + 1` bits below them.
    fn raise_divisor(&mut self)
        ensures { Adds self.old self.new spec.RaiseDivisor }
    {
        self.emit(Bits(BitsOp::Lzcnt, Rcx, R9));
        self.emit(Shift(ShiftOp::Shl, R9));
        self.flip_count();
        self.emit(Mov(Rax, Reg(R8)));
        self.emit(ShiftImm(ShiftOp::Shr, Rax, 1));
        self.emit(Shift(ShiftOp::Shr, Rax));
        self.emit(Alu(AluOp::Add, R9, Reg(Rax)));
    }

    fn halve_dividend(&mut self)
        ensures { Adds self.old self.new spec.HalveDividend }
    {
        self.emit(Mov(Rax, Reg(Rsi)));
        self.emit(ShiftImm(ShiftOp::Shr, Rax, 1));
        self.emit(Mov(Rdx, Reg(Rdi)));
        self.emit(ShiftImm(ShiftOp::Shl, Rdx, 63));
        self.emit(Alu(AluOp::Add, Rax, Reg(Rdx)));
        self.emit(Mov(Rdx, Reg(Rdi)));
        self.emit(ShiftImm(ShiftOp::Shr, Rdx, 1));
    }

    /// Gives the quotient or one less, and puts the divisor back.
    fn guess_quotient(&mut self)
        ensures { Adds self.old self.new spec.GuessQuotient }
    {
        self.emit(Div(R9));
        self.emit(Shift(ShiftOp::Shr, Rax));
        self.flip_count();
        self.emit(Shift(ShiftOp::Shr, R9));
        self.emit(Alu(AluOp::Sub, Rax, Imm(1)));
        self.emit(Alu(AluOp::Adc, Rax, Imm(0)));
    }

    /// Keeps the guess in `rcx`, and takes that many divisors from the dividend.
    fn take_product(&mut self)
        ensures { Adds self.old self.new spec.TakeProduct }
    {
        self.emit(Mov(Rcx, Reg(Rax)));
        self.emit(Mul(R8));
        self.emit(Alu(AluOp::Sub, Rsi, Reg(Rax)));
        self.emit(Alu(AluOp::Sbb, Rdi, Reg(Rdx)));
        self.emit(Mov(Rax, Reg(Rcx)));
        self.emit(Imul(Rax, Reg(R9)));
        self.emit(Alu(AluOp::Sub, Rdi, Reg(Rax)));
    }

    fn try_subtracting(&mut self)
        ensures { Adds self.old self.new spec.TrySubtracting }
    {
        self.emit(Mov(Rax, Reg(Rcx)));
        self.emit(Alu(AluOp::Add, Rax, Imm(1)));
        self.emit(Mov(Rdx, Imm(0)));
        self.emit(Alu(AluOp::Sub, Rsi, Reg(R8)));
        self.emit(Alu(AluOp::Sbb, Rdi, Reg(R9)));
    }

    fn add_back(&mut self)
        ensures { Adds self.old self.new spec.AddBack }
    {
        self.emit(Mov(Rax, Reg(Rcx)));
        self.emit(Alu(AluOp::Add, Rsi, Reg(R8)));
        self.emit(Alu(AluOp::Adc, Rdi, Reg(R9)));
    }
}

fn divide_naturals(pass: &mut Codegen<'_>)
    ensures { Adds pass.old pass.new spec.DivideNaturals }
{
    let wide = pass.asm.new_label();
    let to_wide = wide.label();
    let done = pass.asm.new_label();
    let to_done = done.label();

    pass.emit(Mov(Rsi, Reg(Rax)));
    pass.emit(Mov(Rdi, Reg(Rdx)));
    pass.jump_if(R9, NotEqual, Imm(0), to_wide);
    pass.by_one_word();
    pass.asm.jump(RelativeOp::Jump, to_done);

    pass.asm.bind(wide);
    pass.raise_divisor();
    pass.halve_dividend();
    pass.guess_quotient();
    pass.take_product();
    pass.try_subtracting();
    pass.asm.jump(RelativeOp::JumpIf(AboveOrEqual), to_done);
    pass.add_back();
    pass.asm.bind(done);
}
