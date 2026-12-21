// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sign of a double, in Mid written by hand.

use ids::Class;
use machine::{Float, Width};
use mid::{BinOp, Func, Inst, LaneOp, LaneSet, Term};
use mid_func::operand::reg;
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn negates(f: &mut Func) {
    build::clear(f);
    let src = build::fresh(f, Class::Float);
    build::push_result(f, src);
    f.params = support::run::from(0, 1);
    let (entry, dst) = (build::label(f), build::fresh(f, Class::Float));
    build::start(f, entry);
    let format = Float::F64;
    build::push(
        f,
        Inst::FloatNeg {
            f: format,
            dst,
            src,
        },
    );
    let first = f.noperands;
    build::push_operand(f, reg(dst));
    let values = support::run::from(first, first + 1);
    build::end(f, entry, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, machine: LaneSet, stays: bool) {
    negates(t.function);
    let effort = Effort {
        unrolls: false,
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
        machine,
    );
    let f = &*t.function;
    let mut found = false;
    for row in 0..f.ninsts {
        found |= matches!(f.insts[row], Inst::FloatNeg { .. });
    }
    let holds = matches!(outcome, Outcome::Ok) && found == stays;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        let mut machine = lanes::NONE;
        case(t, "with no lanes it stays", machine, true);
        lanes::add(&mut machine, LaneOp::Each { op: BinOp::Xor }, Width::W32);
        case(t, "it turns by a line on lanes", machine, false);
    }
}
