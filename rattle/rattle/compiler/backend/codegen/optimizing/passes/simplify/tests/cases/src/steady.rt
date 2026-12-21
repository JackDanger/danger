// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A division of values that a long loop keeps, after more such lines than may leave it.

use crate::{report, simplified};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, DivOp, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

/// How many blocks the loop has, each with a line that could leave.
const LONG: u32 = 1100;

fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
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

fn differs(lhs: Reg, rhs: Operand) -> Test {
    let (cond, w, lhs) = (Cond::Ne, Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

fn divides(f: &mut Func) {
    build::clear(f);
    let [place, key, square, word, divisor, quotient] = [0; 6].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, place);
    build::push_result(f, key);
    f.params = support::run::from(0, 2);
    let [entry, head, stuck, after] = [0; 4].map(|_| build::label(f));
    build::start(f, entry);
    build::end(f, entry, Term::Jump { to: head });

    let mut at = head;
    for k in 0..LONG {
        let next = build::label(f);
        build::start(f, at);
        let from = if k == 0 { key } else { square };
        bin(f, BinOp::Mul, square, from, reg(from));
        let addr = Addr {
            base: Base::Reg { reg: place },
            index: Index::None,
            disp: 8 * k as i32,
        };
        let (w, dst) = (Width::W64, word);
        build::push(f, Inst::Load { w, dst, addr });
        let (test, yes, no) = (differs(word, reg(square)), next, stuck);
        build::end(f, at, Term::Branch { test, yes, no });
        at = next;
    }
    let last = build::label(f);
    build::start(f, at);
    bin(f, BinOp::Xor, divisor, key, imm(5));
    let (test, yes, no) = (differs(divisor, imm(0)), last, stuck);
    build::end(f, at, Term::Branch { test, yes, no });
    build::start(f, last);
    let division = Inst::Div {
        op: DivOp::Div,
        s: Size::S64,
        dst: quotient,
        lhs: reg(key),
        rhs: reg(divisor),
    };
    build::push(f, division);
    bin(f, BinOp::Add, place, place, reg(quotient));
    let (test, yes, no) = (differs(word, imm(0)), head, after);
    build::end(f, last, Term::Branch { test, yes, no });
    build::start(f, stuck);
    build::end(f, stuck, Term::Stuck);

    build::start(f, after);
    let start = f.noperands;
    build::push_operand(f, reg(place));
    let values = support::run::from(start, start + 1);
    build::end(f, after, Term::Return { values });
}

pub fn run(t: &mut Tables) {
    divides(t.function);
    let is_done = simplified(t, true);
    let lines = &t.function.insts[..t.function.ninsts];
    let stays = lines.iter().any(|line| matches!(line, Inst::Div { .. }));
    report("a steady division leaves a long loop", is_done && !stays);
}
