// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short spellings of the instructions and branches that the expansions are made of.

ghost { from Rattle.expand_theory.specs.Running use Into, Lines };
ghost { from Rattle.machine.types use Size, Width };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized, block_row, closed };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use BinOp, Cond, Inst, Operand, Term, Test-Type as Test };

use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;

pub fn bin_to(out: &mut Func, op: BinOp, s: Size, dst: Reg, reg: Reg, rhs: Operand)
    requires { Sized out.old }
    ensures {
        Sized out.new × Lines out.old out.new (plain (Inst.Bin op s dst (Operand.Reg reg) rhs) ∷ [])
    }
{
    let lhs = Operand::Reg { reg };
    build::push(
        out,
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
}

pub fn bin(out: &mut Func, op: BinOp, s: Size, lhs: Reg, rhs: Operand) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new × Into out.old out.new (Inst.Bin op s result (Operand.Reg lhs) rhs) result
    }
{
    let dst = build::fresh(out, Class::Int);
    bin_to(out, op, s, dst, lhs, rhs);
    dst
}

/// The number shifted right by what the register holds.
pub fn shifted(out: &mut Func, bits: u64, by: Reg) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × Into out.old out.new
            (Inst.Bin BinOp.Shr Size.S64 result (Operand.Imm bits) (Operand.Reg by))
            result
    }
{
    let dst = build::fresh(out, Class::Int);
    let line = Inst::Bin {
        op: BinOp::Shr,
        s: Size::S64,
        dst,
        lhs: Operand::Imm { bits },
        rhs: Operand::Reg { reg: by },
    };
    build::push(out, line);
    dst
}

/// The lesser of the register's word and the number.
pub fn at_most(out: &mut Func, reg: Reg, bits: u64) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × Into out.old out.new
            (Inst.Select
              (Test.Int Cond.Ugt Width.W64 (Operand.Reg reg) (Operand.Imm bits))
              result
              (Operand.Imm bits)
              (Operand.Reg reg))
            result
    }
{
    let dst = build::fresh(out, Class::Int);
    let most = Operand::Imm { bits };
    let line = Inst::Select {
        test: test(Cond::Ugt, reg, most),
        dst,
        yes: most,
        no: Operand::Reg { reg },
    };
    build::push(out, line);
    dst
}

/// The low bits of the register.
pub fn low(out: &mut Func, from: Width, src: Reg) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Zext from result src) result }
{
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Zext { from, dst, src });
    dst
}

pub fn into_new(out: &mut Func, src: Operand) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Move result src) result }
{
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Move { dst, src });
    dst
}

/// A comparison of whole words.
pub fn test(cond: Cond, reg: Reg, rhs: Operand) -> Test
    ensures { result ≡ Test.Int cond Width.W64 (Operand.Reg reg) rhs }
{
    let w = Width::W64;
    let lhs = Operand::Reg { reg };
    Test::Int { cond, w, lhs, rhs }
}

pub fn branch(out: &mut Func, block: Label, test: Test, yes: Label, no: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × (out.old.full ≡ false → (block_row out.old block.id).insts.first ≤ out.old.ninsts)
    }
    ensures {
        Sized out.new
        × (out.new.full ≡ false → out.new ≡ closed out.old block.id (Term.Branch test yes no))
    }
{
    build::end(out, block, Term::Branch { test, yes, no });
}

/// Whether the tables of blocks and registers have room for the most that a jump, a division or a
/// chain of copies adds.
pub fn has_room(out: &Func) -> bool
    requires { Sized out.now }
{
    out.nblocks + 24 <= mid::BLOCKS && out.nregs + 32 <= mid::MAX_GROWN_REGS
}
