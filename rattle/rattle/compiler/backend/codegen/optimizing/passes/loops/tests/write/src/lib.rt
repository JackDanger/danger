// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes functions whose block 0 jumps to block 1 and whose last block returns.

use ids::{Case, Label, Run};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Otherwise, Reg, Term, Test};
use mid_func::build;

/// The parameters, which the function starts with.
pub const COUNTER: Reg = Reg { id: 0 };

pub const BOUND: Reg = Reg { id: 1 };

pub const FLAG: Reg = Reg { id: 2 };

pub const COPY: Reg = Reg { id: 3 };

pub const NEXT: Reg = Reg { id: 4 };

pub const DOWN: u64 = u64::MAX;

#[derive(Drop)]
pub struct Block {
    pub lines: Vec<Inst>,
    pub end: Term,
}

pub fn block(lines: &[Inst], end: Term) -> Block {
    Block {
        lines: lines.to_vec(),
        end,
    }
}

pub fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

pub fn imm(bits: u64) -> Operand {
    Operand::Imm { bits }
}

pub fn add(s: Size, dst: Reg, src: Reg, by: u64) -> Inst {
    Inst::Bin {
        op: BinOp::Add,
        s,
        dst,
        lhs: reg(src),
        rhs: imm(by),
    }
}

pub fn step(counter: Reg, by: u64) -> Inst {
    add(Size::S64, counter, counter, by)
}

pub fn copy(dst: Reg, src: Reg) -> Inst {
    Inst::Move { dst, src: reg(src) }
}

fn at(base: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp: 0,
    }
}

pub fn load(dst: Reg, from: Reg) -> Inst {
    Inst::Load {
        w: Width::W8,
        dst,
        addr: at(from),
    }
}

pub fn store(to: Reg) -> Inst {
    Inst::Store {
        w: Width::W8,
        addr: at(to),
        src: imm(0),
    }
}

pub fn jump(id: u32) -> Term {
    Term::Jump { to: Label { id } }
}

pub fn branch(cond: Cond, w: Width, lhs: Operand, rhs: Operand, yes: u32, no: u32) -> Term {
    Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes: Label { id: yes },
        no: Label { id: no },
    }
}

pub fn on_flag(yes: u32, no: u32) -> Term {
    branch(Cond::Eq, Width::W64, reg(FLAG), imm(0), yes, no)
}

/// A switch on the flag, whose four cases go to blocks 2, 2, 3 and 3.
pub fn switch(otherwise: u32) -> Term {
    Term::Switch {
        on: FLAG,
        cases: Run { first: 0, len: 4 },
        otherwise: Otherwise::Goto {
            to: Label { id: otherwise },
        },
    }
}

/// The function returns `returned`.
pub fn write(f: &mut Func, blocks: &[Block], returned: Reg) {
    build::clear(f);
    f.nregs = 5;
    f.params = Run { first: 0, len: 3 };
    for parameter in [COUNTER, BOUND, FLAG] {
        build::push_result(f, parameter);
    }
    build::push_operand(f, reg(returned));
    for key in 0..4 {
        let to = Label { id: 2 + key / 2 };
        build::push_case(
            f,
            Case {
                key: key as u64,
                to,
            },
        );
    }
    for _ in 0..blocks.len() + 2 {
        build::label(f);
    }

    write_block(f, 0, &[], jump(1));
    for index in 0..blocks.len() {
        write_block(f, index + 1, &blocks[index].lines, blocks[index].end);
    }
    let values = Run { first: 0, len: 1 };
    write_block(f, blocks.len() + 1, &[], Term::Return { values });
}

fn write_block(f: &mut Func, index: usize, lines: &[Inst], end: Term) {
    let label = Label { id: index as u32 };
    build::start(f, label);
    for line in lines {
        build::push(f, *line);
    }
    build::end(f, label, end);
}
