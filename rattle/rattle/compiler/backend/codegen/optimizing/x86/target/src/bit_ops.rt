// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pairs the operations on one bit with their forms after allocation.

ghost { from Rattle.low_pairs.specs.Pairing use Filled, Fresh, Step };
ghost { from Rattle.wide_x64_low.specs.Low use x64 };
ghost { from Rattle.x64.types use Rm };
ghost { from Rattle.x64_machine.specs.Same use rm_pairs, unless_test };

use crate::operands::{read_rm, same_imm};
use low_pairs::Pairs;
use machine::Reg;
use x64::{BitOp, Op, Rm};

fn write_unless_test(p: &mut Pairs, op: BitOp, x: Reg, l: Reg)
    requires { p.old.nwrites < 2 }
    ensures { Step p.old p.new 0 (unless_test op (rm_pairs (Rm.Reg x) (Rm.Reg l))) }
{
    if op != BitOp::Test {
        p.write(x, l);
    }
}

pub fn single_bits(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::TestImm { a, imm } => {
            if let Op::TestImm { a: a2, imm: imm2 } = after {
                p.alike = same_imm(imm, imm2);
                read_rm(p, a, a2);
            }
        }
        Op::Bit { op, s, dst, at } => {
            if let Op::Bit {
                op: op2,
                s: s2,
                dst: dst2,
                at: at2,
            } = after
            {
                p.alike = op == op2 && s == s2;
                p.read(dst, dst2);
                p.read(at, at2);
                write_unless_test(p, op, dst, dst2);
            }
        }
        _ => {}
    }
}
