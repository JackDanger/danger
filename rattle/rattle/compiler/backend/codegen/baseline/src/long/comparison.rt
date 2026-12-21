// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons of 128-bit integers.

ghost { from Rattle.mir.specs.Meaning use binary_op_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds };
ghost { from Rattle.x64_backend.specs.Statements.Forms use compares };
ghost { use Rattle.x64_refinement.specs.Internal.Long as spec };

use crate::codegen::Codegen;
use crate::long::Long;
use crate::number::integer::less;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, Condition, Register};
use mir::BinaryOp;

impl<'a> Codegen<'a> {
    pub fn long_comparison(&mut self, op: BinaryOp, long: Long)
        requires { compares op ≡ true }
        ensures { Adds self.old self.new (spec.LongComparison (binary_op_of op) long.signed) }
    {
        // Whether each is less than the other, as two numbers that are ordered as they are.
        self.is_less(Rsi, (R8, R9), (Rax, Rdx), long);
        self.is_less(Rdi, (Rax, Rdx), (R8, R9), long);
        self.emit(Alu(AluOp::Cmp, Rsi, Reg(Rdi)));
        self.use_comparison(op);
    }

    fn use_comparison(&mut self, op: BinaryOp)
        requires { compares op ≡ true }
        ensures { Adds self.old self.new (spec.UseComparison (binary_op_of op)) }
    {
        match op {
            BinaryOp::Eq => self.set(Equal),
            BinaryOp::Ne => self.set(NotEqual),
            BinaryOp::Lt => self.set(Below),
            BinaryOp::Le => self.set(BelowOrEqual),
            BinaryOp::Gt => self.set(Above),
            BinaryOp::Ge => self.set(AboveOrEqual),
            BinaryOp::ThreeWay => self.ordering(false),

            BinaryOp::Min(_) => self.take_pair_if(Above),
            BinaryOp::Max(_) => self.take_pair_if(Below),
            _ => unreachable!(),
        }
    }

    pub fn take_pair_if(&mut self, condition: Condition)
        ensures { Adds self.old self.new (spec.TakeRightIf condition) }
    {
        self.emit(Cmov(condition, Rax, R8));
        self.emit(Cmov(condition, Rdx, R9));
    }

    fn is_less(
        &mut self,
        to: Register,
        left: (Register, Register),
        right: (Register, Register),
        long: Long,
    )
        ensures {
            Adds self.old self.new (spec.IsLess to left.0 left.1 right.0 right.1 long.signed)
        }
    {
        self.emit(Mov(to, Imm(0)));
        self.emit(Mov(Rcx, Reg(left.1)));
        self.emit(Alu(AluOp::Cmp, left.0, Reg(right.0)));
        self.emit(Alu(AluOp::Sbb, Rcx, Reg(right.1)));
        self.emit(Set(less(long.signed), to));
    }
}
