// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test against an infinity keeps its branch.

use crate::{report, simplified};
use ids::Class;
use machine::Float;
use mid::{FloatCond, Func, Inst, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

/// Gives the first float if it is below the limit, and else the second.
fn picks(f: &mut Func, limit: f64) {
    build::clear(f);
    let [first, second, bound, picked] = [0; 4].map(|_| build::fresh(f, Class::Float));
    build::push_result(f, first);
    build::push_result(f, second);
    f.params = support::run::from(0, 2);
    let [entry, yes, no, after] = [0; 4].map(|_| build::label(f));
    build::start(f, entry);
    let (dst, src) = (bound, imm(limit.to_bits()));
    build::push(f, Inst::Move { dst, src });
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: first,
        rhs: bound,
    };
    build::end(f, entry, Term::Branch { test, yes, no });
    for (arm, from) in [(yes, first), (no, second)] {
        build::start(f, arm);
        let (dst, src) = (picked, reg(from));
        build::push(f, Inst::Move { dst, src });
        build::end(f, arm, Term::Jump { to: after });
    }
    build::start(f, after);
    let start = f.noperands;
    build::push_operand(f, reg(picked));
    let values = support::run::from(start, start + 1);
    build::end(f, after, Term::Return { values });
}

fn branches(f: &Func) -> bool {
    let mut blocks = f.blocks[..f.nblocks].iter();
    blocks.any(|block| matches!(block.term, Term::Branch { .. }))
}

pub fn run(t: &mut Tables) {
    for (name, limit) in [
        ("a test against an infinity stays a branch", f64::INFINITY),
        ("a test against another number is a select", 2.5),
    ] {
        picks(t.function, limit);
        let is_done = simplified(t, false);
        report(name, is_done && branches(t.function) == limit.is_infinite());
    }
}
