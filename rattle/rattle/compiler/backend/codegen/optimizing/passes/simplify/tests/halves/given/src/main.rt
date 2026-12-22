// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two words that the caller hands in are joined once, for a loop that reads them side by side.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

/// Adds the 16 bytes of its last two parameters to each item.
fn adds(f: &mut Func) {
    build::clear(f);
    let params = [Class::Int, Class::Int, Class::Float, Class::Float].map(|it| build::fresh(f, it));
    for param in params {
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 4);
    let [entry, turn, after] = [0; 3].map(|_| build::label(f));
    let at = build::fresh(f, Class::Int);
    build::start(f, entry);
    build::push(
        f,
        Inst::Move {
            dst: at,
            src: imm(0),
        },
    );
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    let (base, scale, w) = (Base::Reg { reg: ITEMS }, Scale::X8, Width::W64);
    let index = Index::Scaled { reg: at, scale };
    let places = [0, 8].map(|disp| Addr { base, index, disp });
    let words = [0; 2].map(|_| build::fresh(f, Class::Float));
    let sums = [0; 2].map(|_| build::fresh(f, Class::Float));
    for k in 0..2 {
        let (dst, addr) = (words[k], places[k]);
        build::push(f, Inst::Load { w, dst, addr });
    }
    for k in 0..2 {
        let line = Inst::Lanes {
            op: ADD,
            w: Width::W8,
            dst: sums[k],
            lhs: reg(words[k]),
            rhs: reg(params[2 + k]),
        };
        build::push(f, line);
    }
    for k in 0..2 {
        let (addr, src) = (places[k], reg(sums[k]));
        build::push(f, Inst::Store { w, addr, src });
    }
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: at,
        lhs: reg(at),
        rhs: imm(2),
    };
    build::push(f, step);
    let (cond, lhs, rhs) = (Cond::Ult, reg(at), reg(END));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });

    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

fn is_half(f: &Func, a: Operand) -> bool {
    matches!(a, Operand::Reg { reg } if matches!(f.classes[reg.id as usize], Class::Low | Class::High))
}

fn reads_halves(t: &mut Tables) -> bool {
    adds(t.function);
    let effort = Effort {
        unrolls: false,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 0,
    };
    let mut machine = lanes::NONE;
    lanes::add(&mut machine, ADD, Width::W8);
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
    let mut halves = 0;
    for row in 0..f.ninsts {
        halves += matches!(f.insts[row], Inst::Lanes { rhs, .. } if is_half(f, rhs)) as u32;
    }
    matches!(outcome, Outcome::Ok) && halves == 2
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let holds = reads_halves(&mut tables.passes);
        println!("{}: a pair of parameters", if holds { "ok" } else { "FAILED" });
    }
}
