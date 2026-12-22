// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of the lower or the higher of two words against one of them.

use crate::{report, simplified};
use ids::Class;
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::reg;
use o3_passes::Tables;

const A: Reg = Reg { id: 0 };

const B: Reg = Reg { id: 1 };

const PICKED: Reg = Reg { id: 2 };

fn int(cond: Cond, w: Width, lhs: Reg, rhs: Reg) -> Test {
    let (lhs, rhs) = (reg(lhs), reg(rhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Picks `yes` where the order holds and else the other word, and traps where `traps` holds.
fn picks(f: &mut Func, order: Test, yes: Reg, traps: Test) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, trap, after) = (build::label(f), build::label(f), build::label(f));
    let dst = build::fresh(f, Class::Int);
    build::start(f, entry);
    let line = Inst::Select {
        test: order,
        dst,
        yes: reg(yes),
        no: reg(if yes.id == A.id { B } else { A }),
    };
    build::push(f, line);
    let end = Term::Branch {
        test: traps,
        yes: trap,
        no: after,
    };
    build::end(f, entry, end);
    build::start(f, trap);
    let addr = Addr {
        base: Base::Reg { reg: A },
        index: Index::None,
        disp: 0,
    };
    let (w, src) = (Width::W64, reg(B));
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(dst));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

pub fn run(t: &mut Tables) {
    let below = int(Cond::Ult, Width::W64, A, B);
    let passes = int(Cond::Ugt, Width::W64, PICKED, B);
    let lacks = int(Cond::Ult, Width::W64, PICKED, A);
    let over = int(Cond::Ugt, Width::W64, PICKED, A);
    let signed = int(Cond::Slt, Width::W64, A, B);
    let halves = int(Cond::Ult, Width::W32, A, B);
    let cases = [
        ("the lower of two is at most each", below, A, passes, false),
        ("the higher of two is at least each", below, B, lacks, false),
        ("the higher may pass one of them", below, B, over, true),
        ("an order with a sign says nothing", signed, A, passes, true),
        (
            "an order of the low halves says nothing",
            halves,
            A,
            passes,
            true,
        ),
    ];
    for (name, order, yes, traps, stays) in cases {
        picks(t.function, order, yes, traps);
        let is_done = simplified(t, false);
        let tests = matches!(t.function.blocks[0].term, Term::Branch { .. });
        report(name, is_done && tests == stays);
    }
}
