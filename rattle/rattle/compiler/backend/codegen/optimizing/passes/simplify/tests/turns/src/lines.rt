// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short spellings for Mid written by hand.

use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::reg;

/// Starts the entry of a function of `params` words, the registers from 0 on.
pub fn open(f: &mut Func, params: usize) -> Label {
    build::clear(f);
    for _ in 0..params {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, params);
    let entry = build::label(f);
    build::start(f, entry);
    entry
}

pub fn local(f: &mut Func) -> Reg {
    build::fresh(f, Class::Int)
}

pub fn set(f: &mut Func, dst: Reg, src: Operand) {
    build::push(f, Inst::Move { dst, src });
}

pub fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S64, reg(lhs));
    build::push(
        f,
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
}

/// The word at this index.
pub fn item(base: Reg, index: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X8,
        },
        disp: 0,
    }
}

/// The word so far from the base.
pub fn word(base: Reg, disp: i32) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp,
    }
}

pub fn load(f: &mut Func, dst: Reg, addr: Addr) {
    let w = Width::W64;
    build::push(f, Inst::Load { w, dst, addr });
}

pub fn store(f: &mut Func, addr: Addr, src: Operand) {
    let w = Width::W64;
    build::push(f, Inst::Store { w, addr, src });
}

pub fn words(cond: Cond, lhs: Reg, rhs: Operand) -> Test {
    let (w, lhs) = (Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

pub fn branch(f: &mut Func, from: Label, test: Test, yes: Label, no: Label) {
    build::end(f, from, Term::Branch { test, yes, no });
}

pub fn jump(f: &mut Func, from: Label, to: Label) {
    build::end(f, from, Term::Jump { to });
}

/// Fills the block with a return of the value.
pub fn give(f: &mut Func, block: Label, value: Operand) {
    build::start(f, block);
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    build::end(f, block, Term::Return { values });
}
