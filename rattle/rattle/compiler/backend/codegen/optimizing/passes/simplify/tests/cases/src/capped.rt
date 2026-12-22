// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A test of a word that is held to a number, against that number.
use crate::{report, simplified};
use ids::Class;
use machine::Width;
use mid::{Cond, Func, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const LEN: Reg = Reg { id: 0 };

fn against(cond: Cond, lhs: Reg, n: u64) -> Test {
    let (w, lhs, rhs) = (Width::W64, reg(lhs), imm(n));
    Test::Int { cond, w, lhs, rhs }
}

/// Gives the length where it is below `bound` and else 5, and traps unless that is 5.
fn caps(f: &mut Func, bound: u64) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = support::run::from(0, 1);
    let (entry, trap, after) = (build::label(f), build::label(f), build::label(f));
    let dst = build::fresh(f, Class::Int);
    build::start(f, entry);
    let line = Inst::Select {
        test: against(Cond::Ult, LEN, bound),
        dst,
        yes: reg(LEN),
        no: imm(5),
    };
    build::push(f, line);
    let end = Term::Branch {
        test: against(Cond::Ne, dst, 5),
        yes: trap,
        no: after,
    };
    build::end(f, entry, end);
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(LEN));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

fn selects(f: &Func) -> bool {
    let insts = f.blocks[0].insts;
    let mut rows = insts.first..insts.first + insts.len;
    rows.any(|row| matches!(f.insts[row as usize], Inst::Select { .. }))
}

pub fn run(t: &mut Tables) {
    let cases = [
        ("the lesser of a word and 5 is tested as the word", 5, false),
        ("a higher bound lets 5 through both ways", 9, true),
    ];
    for (name, bound, stays) in cases {
        caps(t.function, bound);
        let is_done = simplified(t, false);
        report(name, is_done && selects(t.function) == stays);
    }
}
