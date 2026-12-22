// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The test that a signed sum of 16 bits fits.
use crate::{report, simplified};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const WORDS: [Reg; 3] = [Reg { id: 0 }, Reg { id: 1 }, Reg { id: 2 }];

fn below(f: &mut Func, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (cond, w, lhs) = (Cond::Slt, Width::W16, reg(lhs));
    let test = Test::Int { cond, w, lhs, rhs };
    build::push(f, Inst::Set { test, dst });
    dst
}

/// Adds the first two words, and traps where the sum's order to `term` isn't the second's sign.
fn adds(f: &mut Func, term: Reg) {
    build::clear(f);
    for _ in 0..WORDS.len() {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, WORDS.len());
    let (entry, trap, after) = (build::label(f), build::label(f), build::label(f));
    let sum = build::fresh(f, Class::Int);
    build::start(f, entry);
    let line = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: sum,
        lhs: reg(WORDS[0]),
        rhs: reg(WORDS[1]),
    };
    build::push(f, line);
    let (order, sign) = (below(f, sum, reg(term)), below(f, WORDS[1], imm(0)));
    let test = Test::Int {
        cond: Cond::Ne,
        w: Width::W8,
        lhs: reg(order),
        rhs: reg(sign),
    };
    let (yes, no) = (trap, after);
    build::end(f, entry, Term::Branch { test, yes, no });
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(sum));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

fn shifts(f: &Func) -> bool {
    let insts = f.blocks[0].insts;
    let mut rows = insts.first..insts.first + insts.len;
    rows.any(|row| matches!(f.insts[row as usize], Inst::Bin { op: BinOp::Shl, .. }))
}

pub fn run(t: &mut Tables) {
    let cases = [
        ("a short sum is tested at the top of 32 bits", 0, true),
        ("an order to another word is no test for overflow", 2, false),
    ];
    for (name, term, is_raised) in cases {
        adds(t.function, WORDS[term]);
        let is_done = simplified(t, false);
        report(name, is_done && shifts(t.function) == is_raised);
    }
}
