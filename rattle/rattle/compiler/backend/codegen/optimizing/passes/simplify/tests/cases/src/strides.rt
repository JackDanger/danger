// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A place that takes a step short of the end, and meets another way before the test of the end.
use crate::{report, simplified};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::reg;
use o3_passes::Tables;

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const STEP: Reg = Reg { id: 2 };

fn below(f: &mut Func, from: Label, lhs: Reg, rhs: Reg, yes: Label, no: Label) {
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(lhs), reg(rhs));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, from, Term::Branch { test, yes, no });
}

fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Reg) {
    let (s, lhs, rhs) = (Size::S64, reg(lhs), reg(rhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

/// Steps where the rest is longer than the step. The rest means that only if `low` is the place.
fn steps(f: &mut Func, low: Reg) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, inside, fits) = (build::label(f), build::label(f), build::label(f));
    let (other, join) = (build::label(f), build::label(f));
    let (trap, after) = (build::label(f), build::label(f));
    let (rest, next) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));

    build::start(f, entry);
    below(f, entry, low, END, inside, other);
    build::start(f, inside);
    bin(f, BinOp::Sub, rest, END, PLACE);
    below(f, inside, STEP, rest, fits, other);
    build::start(f, fits);
    bin(f, BinOp::Add, next, PLACE, STEP);
    build::end(f, fits, Term::Jump { to: join });
    build::start(f, other);
    let (base, index, disp) = (Base::Reg { reg: PLACE }, Index::None, 0);
    let (w, dst, addr) = (Width::W64, next, Addr { base, index, disp });
    build::push(f, Inst::Load { w, dst, addr });
    build::end(f, other, Term::Jump { to: join });
    build::start(f, join);
    below(f, join, END, next, trap, after);
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(next));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

/// Whether a test follows the sum.
fn tests_sum(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            if let Inst::Bin { op: BinOp::Add, .. } = f.insts[row as usize] {
                let last = match f.blocks[b].term {
                    Term::Jump { to } => to.id as usize,
                    _ => b,
                };
                return matches!(f.blocks[last].term, Term::Branch { .. });
            }
        }
    }
    true
}

pub fn run(t: &mut Tables) {
    let cases = [
        ("a step short of the end loses its test", PLACE, false),
        ("it keeps it where the rest may wrap", STEP, true),
    ];
    for (name, low, stays) in cases {
        steps(t.function, low);
        let is_done = simplified(t, false);
        report(name, is_done && tests_sum(t.function) == stays);
    }
}
