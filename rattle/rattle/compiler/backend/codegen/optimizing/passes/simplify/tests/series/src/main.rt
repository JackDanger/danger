// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop whose counter is a double, in Mid written by hand.

use ids::Class;
use machine::Float;
use mid::{FloatCond, FloatOp, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const VALUE: Reg = Reg { id: 0 };

const START: Reg = Reg { id: 1 };

fn held(f: &mut Func, src: Operand) -> Reg {
    let dst = build::fresh(f, Class::Float);
    build::push(f, Inst::Move { dst, src });
    dst
}

fn apply(func: &mut Func, op: FloatOp, dst: Reg, rhs: Reg) {
    let (f, lhs) = (Float::F64, dst);
    let line = Inst::FloatBin {
        op,
        f,
        dst,
        lhs,
        rhs,
    };
    build::push(func, line);
}

/// Divides by `from`, and by each number that is 3 less, while that is above 1.
fn divides(f: &mut Func, from: Operand) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Float);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, turn, after) = (build::label(f), build::label(f), build::label(f));
    build::start(f, entry);
    let by = held(f, from);
    let three = held(f, imm(3.0f64.to_bits()));
    let one = held(f, imm(1.0f64.to_bits()));
    build::end(f, entry, Term::Jump { to: turn });
    build::start(f, turn);
    apply(f, FloatOp::Div, VALUE, by);
    apply(f, FloatOp::Sub, by, three);
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: one,
        rhs: by,
    };
    let (yes, no) = (turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(VALUE));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, from: Operand, divisions: u32) {
    divides(t.function, from);
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 16000,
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
    let mut found = 0;
    for row in 0..f.ninsts {
        let op = match f.insts[row] {
            Inst::FloatBin { op, .. } => op,
            _ => FloatOp::Add,
        };
        found += matches!(op, FloatOp::Div) as u32;
    }
    let holds = matches!(outcome, Outcome::Ok) && found == divisions;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "from a number it is unrolled", imm(12.0f64.to_bits()), 4);
        case(t, "from an argument it stays", reg(START), 1);
    }
}
