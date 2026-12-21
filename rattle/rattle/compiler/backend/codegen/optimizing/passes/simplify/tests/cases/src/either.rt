// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two carries of a step of a long sum, joined by a select.

use crate::{report, simplified};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test, ThreeOp};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs) = (Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    dst
}

fn below(lhs: Reg, rhs: Reg) -> Test {
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(lhs), reg(rhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Adds two words and a bit. Where the first sum wraps, the second result is `wrapped`.
fn adds(f: &mut Func, wrapped: u64) {
    build::clear(f);
    let [first, second, low, flag, carry] = [0; 5].map(|_| build::fresh(f, Class::Int));
    for param in [first, second, low] {
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let entry = build::label(f);
    build::start(f, entry);
    let bit = bin(f, BinOp::And, low, imm(1));
    let part = bin(f, BinOp::Add, first, reg(second));
    let sum = bin(f, BinOp::Add, part, reg(bit));
    let (test, dst) = (below(sum, part), flag);
    build::push(f, Inst::Set { test, dst });
    let pick = Inst::Select {
        test: below(part, first),
        dst: carry,
        yes: imm(wrapped),
        no: reg(flag),
    };
    build::push(f, pick);
    let start = f.noperands;
    build::push_operand(f, reg(sum));
    build::push_operand(f, reg(carry));
    let values = support::run::from(start, start + 2);
    build::end(f, entry, Term::Return { values });
}

fn carries(f: &Func) -> bool {
    let insts = f.blocks[0].insts;
    let mut rows = insts.first..insts.first + insts.len;
    rows.any(|row| match f.insts[row as usize] {
        Inst::Three { op, .. } => matches!(op, ThreeOp::Carry { .. }),
        _ => false,
    })
}

pub fn run(t: &mut Tables) {
    for (name, wrapped) in [
        ("a select of 1 and a carry is one carry", 1),
        ("a select of 2 is none", 2),
    ] {
        adds(t.function, wrapped);
        let is_done = simplified(t, false);
        report(name, is_done && carries(t.function) == (wrapped == 1));
    }
}
