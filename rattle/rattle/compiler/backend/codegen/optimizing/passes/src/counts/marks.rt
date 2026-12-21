// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A mark for each block: a number for what it does, which changes elsewhere in the function leave alone.

ghost { from Rattle.wide_low.specs.Grown use Sized };

use super::{mix, rows};
use crate::tables::first;
use o3_graph::{Graph, Target};
use object::Symbol;
use wide_x64_low::{Func, Inst, Term};
use x64::{AluOp, Cond, Op, Rm};

/// Marks are below this, so that each takes two digits in a profile. No block has 0.
pub(super) const MARKS: usize = 360;

/// A number for each callee that names a function, and 0 for the others.
pub(super) fn of_callees(graph: &Graph) -> Vec<u32> {
    let mut names = Vec::new();
    for callee in &graph.callees {
        names.push(match callee.target {
            Target::Symbol(Symbol::Function(id)) => (id.to_bits() & 0xffff_ffff) as u32,
            _ => 0,
        });
    }
    names
}

fn arithmetic(op: AluOp) -> u32 {
    match op {
        AluOp::Add | AluOp::Adc => 0,
        AluOp::Sub | AluOp::Sbb => 1,
        AluOp::And => 2,
        AluOp::Or => 3,
        AluOp::Xor => 4,
        AluOp::Cmp => 5,
    }
}

fn on(kind: u32, operand: Rm) -> u32 {
    2 * (kind % 64) + matches!(operand, Rm::Mem { .. }) as u32
}

/// Registers, offsets and numbers don't count, since they follow from other code.
fn of_op(op: Op) -> u32 {
    match op {
        Op::Mov { src, .. } => on(1, src),
        Op::Movzx { src, .. } | Op::Movsx { src, .. } | Op::Movsxd { src, .. } => on(2, src),
        Op::Test { a, .. } | Op::TestImm { a, .. } => on(3, a),
        Op::Unary { dst, .. } => on(4, dst),
        Op::Shift { dst, .. } | Op::ShiftCl { dst, .. } => on(5, dst),
        Op::Imul { src, .. } | Op::ImulImm { src, .. } => on(6, src),
        Op::Cmov { src, .. } => on(7, src),
        Op::Set { dst, .. } => on(8, dst),
        Op::Alu { op, src, .. } => on(16 + arithmetic(op) % 8, src),
        Op::AluTo { op, dst, .. } => on(24 + arithmetic(op) % 8, dst),
        Op::AluImm { op, dst, .. } => on(32 + arithmetic(op) % 8, dst),
        Op::Const { .. } => 128,
        Op::Store { .. } => 129,
        Op::StoreImm { .. } => 130,
        Op::Lea { .. } => 131,
        Op::VecLoad { .. } => 132,
        Op::VecStore { .. } => 133,
        _ => 134,
    }
}

fn of_end(term: Term) -> u32 {
    match term {
        Term::Jcc { cond: Cond::E, .. } => 0,
        Term::Jcc { cond: Cond::Ne, .. } => 1,
        Term::Jcc {
            cond: Cond::B | Cond::Be,
            ..
        } => 2,
        Term::Jcc {
            cond: Cond::A | Cond::Ae,
            ..
        } => 3,
        Term::Jcc { .. } | Term::JccEither { .. } => 4,
        Term::Jmp { .. } => 5,
        Term::Table { .. } => 6,
        Term::Ret => 7,
        Term::Trap => 8,
    }
}

/// Rows that miss count as none, which loses a hint.
pub(super) fn of_blocks(f: &Func, callees: &[u32]) -> Vec<u16>
    requires { Sized f.now }
{
    let mut marks = Vec::new();
    for block in first(&f.blocks, f.nblocks) {
        let mut hash = of_end(block.term) as u64;
        for line in rows(&f.insts, block.insts).unwrap_or(&[]) {
            hash = match *line {
                Inst::Op { op } => mix(hash, of_op(op)),
                Inst::Call { callee } => {
                    let name = callees.get(callee.id as usize).copied().unwrap_or(0);
                    mix(mix(hash, 135), name)
                }
                Inst::Address { .. } => mix(hash, 136),
                _ => hash,
            };
        }
        marks.push((mix(hash, 0) % (MARKS as u64 - 1) + 1) as u16);
    }
    marks
}
