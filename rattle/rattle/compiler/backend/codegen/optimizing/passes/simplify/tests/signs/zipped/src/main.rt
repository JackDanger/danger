// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The halves of two known words, side by side, in Mid written by hand.

use ids::Class;
use machine::Width;
use mid::{Func, Inst, LaneOp, Operand, Term, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn zips(f: &mut Func, op: VectorOp) {
    build::clear(f);
    let entry = build::label(f);
    let (left, right) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let dst = build::fresh(f, Class::Float);
    build::start(f, entry);
    for (dst, bits) in [(left, 0x2_0000_0001), (right, 0x4_0000_0003)] {
        let src = imm(bits);
        build::push(f, Inst::Move { dst, src });
    }
    let (op, w, lhs, rhs) = (LaneOp::Vector { op }, Width::W32, reg(left), reg(right));
    build::push(
        f,
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        },
    );
    let first = f.noperands;
    build::push_operand(f, reg(dst));
    let values = support::run::from(first, first + 1);
    build::end(f, entry, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, op: VectorOp, word: u64) {
    zips(t.function, op);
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
        lanes::NONE,
    );
    let f = &*t.function;
    let mut found = false;
    for row in 0..f.ninsts {
        if let Inst::Move {
            src: Operand::Imm { bits },
            ..
        } = f.insts[row]
        {
            found |= bits == word;
        }
    }
    let holds = matches!(outcome, Outcome::Ok) && found;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "the low halves", VectorOp::ZipLow, 0x3_0000_0001);
        case(t, "the high halves", VectorOp::ZipHigh, 0x4_0000_0002);
    }
}
