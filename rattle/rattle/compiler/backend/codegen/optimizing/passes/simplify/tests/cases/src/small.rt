// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that pick by the sign of a product of their counter, in Mid written by hand.

use crate::report;
use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const CELLS: Reg = Reg { id: 0 };

const LEN: Reg = Reg { id: 1 };

const STEP: Reg = Reg { id: 2 };

const END: Reg = Reg { id: 3 };

fn bin_to(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    bin_to(f, op, dst, lhs, rhs);
    dst
}

/// Ends `block` with the test, and starts the block that follows where it holds.
fn go_on_if(f: &mut Func, block: Label, cond: Cond, lhs: Reg, rhs: Operand, no: Label) -> Label {
    let (w, lhs, yes) = (Width::W64, reg(lhs), build::label(f));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, block, Term::Branch { test, yes, no });
    build::start(f, yes);
    yes
}

/// Stores the product of the place and the step, or the length where that is negative. With
/// `loads`, the cell's own value stands for the place.
fn products(f: &mut Func, loads: bool) {
    build::clear(f);
    for _ in 0..4 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 4);
    let (entry, head, done) = (build::label(f), build::label(f), build::label(f));
    build::start(f, entry);
    let place = bin(f, BinOp::And, STEP, imm(0));
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let body = go_on_if(f, head, Cond::Ult, place, reg(END), done);
    let addr = Addr {
        base: Base::Reg { reg: CELLS },
        index: Index::Scaled {
            reg: place,
            scale: Scale::X8,
        },
        disp: 0,
    };
    let (w, dst) = (Width::W64, build::fresh(f, Class::Int));
    build::push(f, Inst::Load { w, dst, addr });
    let product = bin(f, BinOp::Mul, if loads { dst } else { place }, reg(STEP));
    let test = Test::Int {
        cond: Cond::Slt,
        w,
        lhs: reg(product),
        rhs: imm(0),
    };
    let (yes, no) = (reg(LEN), reg(product));
    build::push(f, Inst::Select { test, dst, yes, no });
    let src = reg(dst);
    build::push(f, Inst::Store { w, addr, src });
    bin_to(f, BinOp::Add, place, place, imm(1));
    build::end(f, body, Term::Jump { to: head });
    build::start(f, done);
    let values = support::run::EMPTY;
    build::end(f, done, Term::Return { values });
}

/// Whether some block stores and has no select.
fn stores_plainly(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let (mut stores, mut picks) = (false, false);
        for row in insts.first..insts.first + insts.len {
            stores |= matches!(f.insts[row as usize], Inst::Store { .. });
            picks |= matches!(f.insts[row as usize], Inst::Select { .. });
        }
        if stores && !picks {
            return true;
        }
    }
    false
}

fn case(t: &mut Tables, name: &str, loads: bool, wanted: bool) {
    products(t.function, loads);
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        lanes::NONE,
    );
    let holds = matches!(outcome, Outcome::Ok) && stores_plainly(t.function) == wanted;
    report(name, holds);
}

pub fn run(t: &mut Tables) {
    case(t, "small numbers lose the select", false, true);
    case(t, "a value from memory keeps it", true, false);
}
