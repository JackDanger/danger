// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that multiply their items together, in Mid written by hand.

mod fields;

use crate::report;
use ids::Class;
use machine::{Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Cond, FloatOp, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp,
};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

fn bin(f: &mut Func, op: BinOp, s: Size, dst: Reg, lhs: Reg, rhs: Operand) {
    let lhs = reg(lhs);
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

/// The product of the items or, with `guarded`, of those that are not 0.
fn multiplies(f: &mut Func, guarded: bool) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, turn, after) = (build::label(f), build::label(f), build::label(f));
    let (at, item) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let (all, next) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));

    build::start(f, entry);
    for (dst, first) in [(at, 0), (all, 1)] {
        let src = imm(first);
        build::push(f, Inst::Move { dst, src });
    }
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled {
            reg: at,
            scale: Scale::X4,
        },
        disp: 0,
    };
    let (w, dst) = (Width::W32, item);
    build::push(f, Inst::Load { w, dst, addr });
    bin(f, BinOp::Mul, Size::S32, next, all, reg(item));
    let (dst, yes) = (all, reg(next));
    if guarded {
        let (cond, lhs, rhs, no) = (Cond::Ne, reg(item), imm(0), reg(all));
        let test = Test::Int { cond, w, lhs, rhs };
        build::push(f, Inst::Select { test, dst, yes, no });
    } else {
        build::push(f, Inst::Move { dst, src: yes });
    }
    bin(f, BinOp::Add, Size::S64, at, at, imm(1));
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(at),
        rhs: reg(COUNT),
    };
    let (yes, no) = (turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });

    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(all));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

/// Whether the function came through, and has lines on lanes.
fn goes_wide(t: &mut Tables) -> Option<bool> {
    let effort = Effort {
        unrolls: true,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 16000,
    };
    let mut machine = lanes::NONE;
    for op in [BinOp::Mul, BinOp::And] {
        lanes::add(&mut machine, LaneOp::Each { op }, Width::W32);
    }
    lanes::add(&mut machine, LaneOp::Each { op: BinOp::Xor }, Width::W64);
    lanes::add(&mut machine, LaneOp::Float { op: FloatOp::Mul }, Width::W64);
    lanes::add(&mut machine, LaneOp::Test { cond: Cond::Eq }, Width::W32);
    for (op, w) in [(VectorOp::AndNot, Width::W32), (VectorOp::Shr, Width::W64)] {
        lanes::add(&mut machine, LaneOp::Vector { op }, w);
    }
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        machine,
    );
    let f = &*t.function;
    let is_wide = (0..f.ninsts).any(|row| matches!(f.insts[row], Inst::Lanes { .. }));
    matches!(outcome, Outcome::Ok).then_some(is_wide)
}

fn case(t: &mut Tables, name: &str, guarded: bool) {
    multiplies(t.function, guarded);
    report(name, goes_wide(t) == Some(!guarded));
}

fn items(t: &mut Tables) {
    fields::multiplies(t.function, true);
    let holds = goes_wide(t) == Some(true) && fields::loads_items(t.function);
    report("floats of long items go to lanes, loaded by items", holds);
    fields::multiplies(t.function, false);
    report("numbers of long items stay", goes_wide(t) == Some(false));
}

pub fn run(t: &mut Tables) {
    case(t, "a product of half words goes to lanes", false);
    case(t, "a product under a test stays as it is", true);
    items(t);
}
