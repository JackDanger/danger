// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Mid's instructions as lines. Moves between registers are left out, so SSA form has the same keys.

use crate::listing::{Kind, Line};
use ids::FnId;
use mid::{Addr, Base, Block, Index, Inst, Operand, Term, Test};

/// A `Graph` and a `Func` both have these.
pub struct Tables<'a> {
    pub blocks: &'a [Block],
    pub instructions: &'a [Inst],
    pub operands: &'a [Operand],
}

#[derive(Clone, Copy)]
pub enum Spot {
    Row(usize),
    EndOf(usize),
}

impl Tables<'_> {
    pub fn for_each_line(&self, mut visit: impl FnMut(Line, Spot)) {
        for (label, block) in self.blocks.iter().enumerate() {
            let first = block.insts.first as usize;
            for row in first..first + block.insts.len as usize {
                if let Some(line) = self.instruction(self.instructions[row]) {
                    visit(line.in_block(label as u32), Spot::Row(row));
                }
            }
            if let Some(line) = terminator(block.term) {
                visit(line.in_block(label as u32), Spot::EndOf(label));
            }
        }
    }

    fn instruction(&self, instruction: Inst) -> Option<Line> {
        Some(match instruction {
            Inst::Move {
                dst,
                src: Operand::Imm { bits },
            } => constant(bits).writing(dst.id),
            Inst::Nop
            | Inst::Move { .. }
            | Inst::Havoc { .. }
            | Inst::AssumeFits { .. }
            | Inst::AssumeIs { .. } => return None,

            Inst::Bin {
                op,
                dst,
                lhs,
                rhs,
                ..
            } => both(Line::value("bin").with(op as u64), lhs, rhs).writing(dst.id),
            Inst::Div {
                op,
                dst,
                lhs,
                rhs,
                ..
            } => both(Line::value("div").with(op as u64), lhs, rhs).writing(dst.id),
            Inst::Lanes { dst, lhs, rhs, .. } => both(Line::value("lanes"), lhs, rhs).writing(
                dst.id,
            ),
            Inst::Un { op, dst, src, .. } => Line::value("un")
                .with(op as u64)
                .reading(src.id)
                .writing(dst.id),
            Inst::Zext { from, dst, src } | Inst::Sext { from, dst, src, .. } => {
                Line::value("ext")
                    .with(from as u64)
                    .reading(src.id)
                    .writing(dst.id)
            }
            Inst::FloatBin { dst, lhs, rhs, .. }
            | Inst::Three {
                dst,
                a: lhs,
                b: rhs,
                ..
            } => {
                Line::new(Kind::Value)
                    .reading(lhs.id)
                    .reading(rhs.id)
                    .writing(dst.id)
            }
            Inst::FloatNeg { dst, src, .. }
            | Inst::IntToFloat { dst, src, .. }
            | Inst::FloatToInt { dst, src, .. }
            | Inst::FloatToFloat { dst, src, .. } => Line::value("float")
                .reading(src.id)
                .writing(dst.id),

            Inst::Set { test, dst } => testing(Line::value("set"), test).writing(dst.id),
            Inst::Select { test, dst, yes, no } => both(
                testing(Line::value("select"), test),
                yes,
                no,
            ).writing(dst.id),

            Inst::Lea { dst, addr } => address(Line::value("lea"), addr).writing(dst.id),
            Inst::Address { dst, at } => Line::value("&").with(at as u64).writing(dst.id),
            Inst::Load { dst, addr, .. } => address(Line::new(Kind::Load), addr).writing(dst.id),
            Inst::Store { addr, src, .. } => if_register(
                address(Line::new(Kind::Store), addr),
                src,
            ),
            Inst::Copy { dst, src, len, .. } => address(
                address(Line::new(Kind::Store), dst),
                src,
            ).with(len as u64),
            Inst::Bulk { dst, src, len, .. } => {
                Line::new(Kind::Store)
                    .tagged("bulk")
                    .reading(dst.id)
                    .reading(src.id)
                    .reading(len.id)
            }

            Inst::Call { callee, args, .. } => {
                let mut line = call(callee);
                for row in args.first..args.first + args.len {
                    line = if_register(line, self.operands[row as usize]);
                }
                line
            }
            _ => Line::new(Kind::Value),
        })
    }
}

pub fn call(callee: FnId) -> Line {
    Line::new(Kind::Call).with(callee.id as u64)
}

pub fn constant(bits: u64) -> Line {
    Line::value("const").with(bits)
}

fn terminator(term: Term) -> Option<Line> {
    match term {
        Term::Branch { test, .. } => Some(testing(Line::new(Kind::Branch), test)),
        Term::Switch { on, .. } => Some(Line::new(Kind::Branch).tagged("switch").reading(on.id)),
        Term::Return { .. } => Some(Line::new(Kind::Return)),
        _ => None,
    }
}

fn operand(line: Line, operand: Operand) -> Line {
    match operand {
        Operand::Reg { reg } => line.reading(reg.id),
        Operand::Imm { bits } => line.with(bits),
    }
}

/// Leaves a constant out of the key, as Low's keys do.
fn if_register(line: Line, operand: Operand) -> Line {
    match operand {
        Operand::Reg { reg } => line.reading(reg.id),
        Operand::Imm { .. } => line,
    }
}

fn both(line: Line, first: Operand, second: Operand) -> Line {
    operand(operand(line, first), second)
}

fn testing(line: Line, test: Test) -> Line {
    match test {
        Test::Int { cond, lhs, rhs, .. } => both(line.with(cond as u64), lhs, rhs),
        Test::Float { cond, lhs, rhs, .. } => line
            .with(cond as u64)
            .reading(lhs.id)
            .reading(rhs.id),
    }
}

fn address(line: Line, addr: Addr) -> Line {
    let line = match addr.base {
        Base::Reg { reg } => line.reading(reg.id),
        Base::Area => line.tagged("area"),
    };
    let line = match addr.index {
        Index::Scaled { reg, .. } => line.tagged("[").reading(reg.id),
        Index::None => line,
    };
    line.with(addr.disp as u64)
}
