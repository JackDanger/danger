// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short loops over words, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test};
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

/// Stores each of `turns` words with some bits flipped.
fn flips(f: &mut Func, turns: u64) {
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
    apply(f, BinOp::Xor, word, imm(5));
    let (addr, src) = (item(TO, at), reg(word));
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

/// `one_by_one` is the number of lines that flip a word in a general register.
fn case(t: &mut Tables, name: &str, turns: u64, one_by_one: u32) {
    flips(t.function, turns);
    let effort = Effort {
        unrolls: true,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 16000,
    };
    let mut machine = lanes::NONE;
    lanes::add(&mut machine, LaneOp::Each { op: BinOp::Xor }, Width::W64);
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
    let mut count = 0;
    for row in 0..f.ninsts {
        count += matches!(f.insts[row], Inst::Bin { op: BinOp::Xor, .. }) as u32;
    }
    let holds = matches!(outcome, Outcome::Ok) && count == one_by_one;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(
            t,
            "16 words go to lanes, and the old loop stays a loop",
            16,
            1,
        );
        case(t, "4 words go to lanes too", 4, 1);
        case(t, "3 words are unrolled", 3, 3);
        case(t, "so are 6, which fill no whole vectors", 6, 6);
        case(t, "8 words go to lanes", 8, 1);
    }
}
