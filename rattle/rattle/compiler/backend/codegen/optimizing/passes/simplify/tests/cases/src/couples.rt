// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop over words that are pairs of floats, in Mid written by hand.

use crate::report;
use ids::Class;
use machine::{Float, Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Cond, FloatOp, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp,
};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

fn item(base: Reg, at: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled {
            reg: at,
            scale: Scale::X8,
        },
        disp: 0,
    }
}

fn apply(f: &mut Func, op: BinOp, dst: Reg, rhs: Operand) {
    let line = Inst::Bin {
        op,
        s: Size::S64,
        dst,
        lhs: reg(dst),
        rhs,
    };
    build::push(f, line);
}

fn moved(f: &mut Func, class: Class, from: Reg) -> Reg {
    let (dst, src) = (build::fresh(f, class), reg(from));
    build::push(f, Inst::Move { dst, src });
    dst
}

fn single(f: &mut Func, op: FloatOp, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let line = Inst::FloatBin {
        op,
        f: Float::F32,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    moved(f, Class::Int, dst)
}

/// Stores the sum and the product of the halves of each of `turns` words, as one word.
fn couples(f: &mut Func, turns: u64) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, turn, after) = (build::label(f), build::label(f), build::label(f));
    let (at, word) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));

    build::start(f, entry);
    let (dst, src) = (at, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    let (w, dst, addr) = (Width::W64, word, item(FROM, at));
    build::push(f, Inst::Load { w, dst, addr });
    let (from, dst, src) = (Width::W32, build::fresh(f, Class::Int), word);
    build::push(f, Inst::Zext { from, dst, src });
    let low = moved(f, Class::Float, dst);
    apply(f, BinOp::Shr, word, imm(32));
    let high = moved(f, Class::Float, word);
    let sum = single(f, FloatOp::Add, low, high);
    let product = single(f, FloatOp::Mul, low, high);
    apply(f, BinOp::Shl, product, imm(32));
    apply(f, BinOp::Or, product, reg(sum));
    let (addr, src) = (item(TO, at), reg(product));
    build::push(f, Inst::Store { w, addr, src });
    apply(f, BinOp::Add, at, imm(1));
    let test = Test::Int {
        cond: Cond::Ult,
        w,
        lhs: reg(at),
        rhs: imm(turns),
    };
    let (yes, no) = (turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });

    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

fn count(f: &Func, wanted: LaneOp) -> u32 {
    let mut found = 0;
    for row in 0..f.ninsts {
        if let Inst::Lanes { op, .. } = f.insts[row] {
            found += lanes::same(op, wanted) as u32;
        }
    }
    found
}

fn vector(op: VectorOp) -> LaneOp {
    LaneOp::Vector { op }
}

fn case(t: &mut Tables) {
    couples(t.function, 1024);
    let effort = Effort {
        unrolls: true,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 16000,
    };
    let mut machine = lanes::NONE;
    let odd = LaneOp::Pick { low: 1, high: 3 };
    for op in [FloatOp::Add, FloatOp::Mul] {
        lanes::add(&mut machine, LaneOp::Float { op }, Width::W32);
    }
    for op in [VectorOp::Narrow, VectorOp::ZipLow, VectorOp::ZipHigh] {
        lanes::add(&mut machine, vector(op), Width::W32);
    }
    for op in [VectorOp::Shl, VectorOp::Shr] {
        lanes::add(&mut machine, vector(op), Width::W64);
    }
    lanes::add(&mut machine, LaneOp::Each { op: BinOp::Or }, Width::W64);
    lanes::add(&mut machine, odd, Width::W32);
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
    report("the search is accepted", matches!(outcome, Outcome::Ok));
    let products = count(f, LaneOp::Float { op: FloatOp::Mul });
    report("eight turns run at once", products >= 4);
    let picks = count(f, odd) == products && count(f, vector(VectorOp::Shr)) == 0;
    report("upper halves are picked", picks);
    let zips = count(f, vector(VectorOp::ZipLow)) == products;
    report(
        "results are zipped",
        zips && count(f, vector(VectorOp::Shl)) == 0,
    );
}

pub fn run(t: &mut Tables) {
    case(t);
}
