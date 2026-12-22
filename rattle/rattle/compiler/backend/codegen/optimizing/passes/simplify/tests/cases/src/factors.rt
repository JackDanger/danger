// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked product of signed numbers of 32 bits is multiplied once.

use crate::report;
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn bin(f: &mut Func, op: BinOp, s: Size, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs) = (build::fresh(f, Class::Int), reg(lhs));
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
    dst
}

fn with_sign(f: &mut Func, src: Reg) -> Reg {
    let (from, to, dst) = (Width::W32, Size::S64, build::fresh(f, Class::Int));
    build::push(f, Inst::Sext { from, to, dst, src });
    dst
}

fn give(f: &mut Func, block: Label, value: Operand) {
    build::start(f, block);
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    build::end(f, block, Term::Return { values });
}

/// Returns `(first op number) * second`, or 0 if the product overflows.
fn checked_product(f: &mut Func, op: BinOp, number: u64) {
    build::clear(f);
    let (first, second) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    build::push_result(f, first);
    build::push_result(f, second);
    f.params = support::run::from(0, 2);
    let (entry, yes, no) = (build::label(f), build::label(f), build::label(f));
    build::start(f, entry);
    let factor = bin(f, op, Size::S32, first, imm(number));
    let (left, right) = (with_sign(f, factor), with_sign(f, second));
    let whole = bin(f, BinOp::Mul, Size::S64, left, reg(right));
    let (from, low) = (Width::W32, build::fresh(f, Class::Int));
    build::push(
        f,
        Inst::Zext {
            from,
            dst: low,
            src: whole,
        },
    );
    let kept = with_sign(f, low);
    let test = Test::Int {
        cond: Cond::Ne,
        w: Width::W64,
        lhs: reg(kept),
        rhs: reg(whole),
    };
    build::end(f, entry, Term::Branch { test, yes, no });
    give(f, yes, imm(0));
    give(f, no, reg(low));
}

fn count(f: &Func, wanted: BinOp) -> u32 {
    let mut found = 0;
    for inst in &f.insts[..f.ninsts] {
        found += matches!(*inst, Inst::Bin { op, .. } if op == wanted) as u32;
    }
    found
}

fn case(t: &mut Tables, name: &str, op: BinOp, number: u64) {
    checked_product(t.function, op, number);
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: true,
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
    let f = &*t.function;
    let is_once = count(f, BinOp::Mul) == 1 && count(f, BinOp::MulHighSigned) == 1;
    let holds = matches!(outcome, Outcome::Ok) && is_once;
    report(name, holds);
}

pub fn run(t: &mut Tables) {
    case(t, "a factor that is not negative", BinOp::And, 0xff_ffff);
    case(t, "a factor that is newer than the other", BinOp::Add, 1);
}
