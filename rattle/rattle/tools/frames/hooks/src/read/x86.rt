// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Low's instructions and the assembler's items as lines.
//!
//! A key leaves out what allocation and layout change: whether an operand is in memory, a place
//! on the stack, and a branch's condition.

use crate::listing::{Kind, Line, NONE, Variable};
use crate::read::mid::{call, constant};
use wide_low::{Inst as Low, Loc, Term};
use wide_x64_low::{FIRST_VIRTUAL, Func};
use x64::{AluOp, Inst, Mem, Op, RSP, Rm};
use x64_asm::Item;

pub fn lines(function: &Func) -> Vec<Line> {
    let mut lines = Vec::new();
    for (label, block) in function.blocks[..function.nblocks].iter().enumerate() {
        for row in block.insts.first..block.insts.first + block.insts.len {
            lines.extend(instruction(function.insts[row as usize]).map(|line| line.in_block(
                label as u32,
            )));
        }
        lines.extend(terminator(block.term).map(|line| line.in_block(label as u32)));
    }
    lines
}

/// `None` for a jump, a label or data.
pub fn item(item: Item) -> Option<Line> {
    let kind = match item {
        Item::Inst {
            inst: Inst::Op { op, .. },
        } => return Some(operation(op)),
        Item::Inst {
            inst: Inst::LeaRip { dst, .. },
        } => return Some(Line::value("&").writing(variable(dst.n))),
        Item::Inst {
            inst: Inst::Call { .. } | Inst::CallTo { .. } | Inst::Jmp { .. } | Inst::Sync { .. },
        } => Kind::Call,
        Item::Inst {
            inst: Inst::JmpTo { .. },
        }
        | Item::Jcc { .. } => Kind::Branch,
        _ => return None,
    };
    Some(Line::new(kind))
}

/// An item doesn't name its callee.
pub fn as_item(line: Line) -> Line {
    match line.kind {
        Kind::Call => Line {
            key: Line::new(Kind::Call).key,
            ..line
        },
        _ => line,
    }
}

/// Whether it makes or leaves the function's stack frame.
pub fn is_bookkeeping(item: Item) -> bool {
    match item {
        Item::Inst {
            inst: Inst::Push { .. } | Inst::Pop { .. } | Inst::Ret,
        } => true,
        Item::Inst {
            inst: Inst::Op { op, .. },
        } => operation(op).writes == variable(RSP.n),
        _ => false,
    }
}

/// Selection gives Mid's registers their own numbers, after the processor's.
fn variable(register: u32) -> Variable {
    register
        .checked_sub(FIRST_VIRTUAL)
        .unwrap_or_else(|| NONE - 1 - register)
}

fn vector(register: u32) -> Variable {
    if register < FIRST_VIRTUAL {
        variable(register) - FIRST_VIRTUAL
    } else {
        variable(register)
    }
}

fn location(loc: Loc) -> Variable {
    match loc {
        Loc::Gpr { reg } => variable(reg.n),
        Loc::Xmm { xmm } => vector(xmm.n),
        _ => NONE,
    }
}

/// After allocation, a virtual register is a slot on the stack.
fn is_on_stack(loc: Loc) -> bool {
    match loc {
        Loc::Gpr { reg } => reg.n >= FIRST_VIRTUAL,
        Loc::Xmm { xmm } => xmm.n >= FIRST_VIRTUAL,
        _ => true,
    }
}

/// A move to or from the stack has the key of the store or the load that layout will write.
fn moving(dst: Loc, src: Loc) -> Line {
    let slot = Mem::Base { base: RSP, disp: 0 };
    let line = match (is_on_stack(dst), is_on_stack(src)) {
        (true, _) => address(Line::new(Kind::Store), slot),
        (_, true) => address(Line::new(Kind::Load), slot),
        _ => Line::new(Kind::Move),
    };
    Line {
        kind: Kind::Move,
        ..line
    }
    .reading(location(src))
    .writing(location(dst))
}

fn instruction(instruction: wide_x64_low::Inst) -> Option<Line> {
    match instruction {
        Low::Op { op } => Some(operation(op)),
        Low::Move { dst, src } => Some(moving(dst, src)),
        Low::Call { callee } => Some(call(callee)),
        Low::Address { dst, .. } => Some(Line::value("&").writing(variable(dst.n))),
        _ => None,
    }
}

fn terminator(term: wide_x64_low::Term) -> Option<Line> {
    match term {
        Term::Jcc { .. } | Term::JccEither { .. } | Term::Table { .. } => Some(Line::new(
            Kind::Branch,
        )),
        _ => None,
    }
}

fn operation(op: Op) -> Line {
    let (load, store) = (Line::new(Kind::Load), Line::new(Kind::Store));

    match op {
        Op::Const { dst, value } => constant(value).writing(variable(dst.n)),
        Op::Mov {
            s: machine::Size::S64,
            dst,
            src: Rm::Reg { reg },
        } => { moving(Loc::Gpr { reg: dst }, Loc::Gpr { reg }) }
        Op::Movaps { dst, src } => moving(Loc::Xmm { xmm: dst }, Loc::Xmm { xmm: src }),
        Op::Mov { dst, src, .. }
        | Op::Movzx { dst, src, .. }
        | Op::Movsx { dst, src, .. }
        | Op::Movsxd { dst, src } => {
            let line = if let Rm::Mem { mem } = src {
                address(load, mem)
            } else {
                reading(Line::value("ext"), src)
            };
            line.writing(variable(dst.n))
        }
        Op::VecLoad { dst, src } | Op::FloatLoad { dst, src, .. } => address(load, src).writing(
            vector(dst.n),
        ),
        Op::Lea { dst, src, .. } => address(Line::value("lea"), src).writing(variable(dst.n)),

        Op::Store { dst, src, .. } => address(store, dst).reading(variable(src.n)),
        Op::StoreImm { dst, .. } => address(store, dst),
        Op::VecStore { dst, src } | Op::FloatStore { dst, src, .. } => address(store, dst).reading(
            vector(src.n),
        ),

        Op::Alu { op, dst, src, .. } => reading(arithmetic(op, Rm::Reg { reg: dst }), src),
        Op::AluTo { op, dst, src, .. } => arithmetic(op, dst).reading(variable(src.n)),
        Op::AluImm { op, dst, .. } => arithmetic(op, dst),
        Op::Test { a, .. } | Op::TestImm { a, .. } => arithmetic(AluOp::Cmp, a),
        Op::Unary { dst, .. } => arithmetic(AluOp::Add, dst),
        Op::Shift { op, dst, .. } | Op::ShiftCl { op, dst, .. } => updating(
            Line::value("shift").with(op as u64),
            dst,
        ),
        Op::Set { dst, .. } => updating(Line::value("set"), dst),

        Op::Imul { dst, src, .. }
        | Op::ImulImm { dst, src, .. }
        | Op::Mulx { high: dst, src, .. } => {
            reading(Line::value("mul"), src).writing(variable(dst.n))
        }
        Op::Cmov { dst, src, .. } => reading(Line::value("select"), src).writing(variable(dst.n)),
        Op::Bits { dst, src, .. } | Op::Three { dst, src, .. } | Op::Rorx { dst, src, .. } => {
            reading(Line::value("bits"), src).writing(variable(dst.n))
        }
        Op::Wide { src, .. } => reading(Line::value("wide"), src),
        Op::FloatArith { dst, first, .. }
        | Op::Vector { dst, first, .. }
        | Op::Fma { dst, first, .. } => {
            Line::value("lanes")
                .reading(vector(first.n))
                .writing(vector(dst.n))
        }
        _ => Line::new(Kind::Value),
    }
}

fn arithmetic(op: AluOp, dst: Rm) -> Line {
    match op {
        AluOp::Cmp => reading(Line::value("cmp"), dst),
        AluOp::Sub => arithmetic(AluOp::Add, dst),
        _ => updating(Line::value("alu").with(op as u64), dst),
    }
}

fn updating(line: Line, operand: Rm) -> Line {
    match operand {
        Rm::Reg { reg } => line.reading(variable(reg.n)).writing(variable(reg.n)),
        Rm::Mem { .. } => reading(line, operand),
    }
}

fn reading(line: Line, operand: Rm) -> Line {
    match operand {
        Rm::Reg { reg }
        | Rm::Mem {
            mem: Mem::Scaled { index: reg, .. },
        } => line.reading(variable(reg.n)),
        Rm::Mem {
            mem: Mem::Base { base, .. },
        } if base.n == RSP.n => line,
        Rm::Mem {
            mem: Mem::Base { base, .. },
        } => line.reading(variable(base.n)),
        Rm::Mem {
            mem: Mem::Indexed { base, index, .. },
        } => line.reading(variable(base.n)).reading(variable(index.n)),
    }
}

/// It has the key that it has in Mid, unless it is on the stack.
fn address(line: Line, mem: Mem) -> Line {
    let line = match mem {
        Mem::Base { base, .. } | Mem::Indexed { base, .. } if base.n == RSP.n => line.tagged(
            "stack",
        ),
        Mem::Base { disp, .. } => line.with(disp as u64),
        Mem::Indexed { disp, .. } | Mem::Scaled { disp, .. } => line.tagged("[").with(disp as u64),
    };
    reading(line, Rm::Mem { mem })
}
