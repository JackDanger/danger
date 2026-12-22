// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Signed tests of a word that was shifted to the right.
use crate::{report, simplified};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const LEAST: u64 = 1 << 63;

/// Shifts its argument, and traps if the result stands so to the number.
fn traps_if(f: &mut Func, count: u64, cond: Cond, n: u64) {
    build::clear(f);
    let [src, dst] = [0; 2].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, src);
    f.params = support::run::from(0, 1);
    let [entry, yes, no] = [0; 3].map(|_| build::label(f));
    build::start(f, entry);
    let (op, s, lhs, rhs) = (BinOp::Sar, Size::S64, reg(src), imm(count));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    let (w, lhs, rhs) = (Width::W64, reg(dst), imm(n));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, entry, Term::Branch { test, yes, no });

    build::start(f, yes);
    let (base, index, disp) = (Base::Reg { reg: src }, Index::None, 0);
    let (addr, src) = (Addr { base, index, disp }, imm(1));
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, yes, Term::Stuck);

    build::start(f, no);
    let first = f.noperands;
    build::push_operand(f, lhs);
    let values = support::run::from(first, first + 1);
    build::end(f, no, Term::Return { values });
}

pub fn run(t: &mut Tables) {
    let (low, high) = (8u64.wrapping_neg(), 7);
    for (name, count, cond, n, traps) in [
        ("half a word is not the least", 1, Cond::Eq, LEAST, false),
        ("a shift by 64 changes nothing", 64, Cond::Eq, LEAST, true),
        ("four bits are no less than -8", 60, Cond::Slt, low, false),
        ("and may be -8", 60, Cond::Sle, low, true),
        ("they are no more than 7", 60, Cond::Sgt, high, false),
        ("and may be 7", 60, Cond::Sge, high, true),
    ] {
        traps_if(t.function, count, cond, n);
        let is_done = simplified(t, false);
        let f = &t.function;
        let mut blocks = f.blocks[..f.nblocks].iter();
        let found = blocks.any(|block| matches!(block.term, Term::Stuck));
        report(name, is_done && found == traps);
    }
}
