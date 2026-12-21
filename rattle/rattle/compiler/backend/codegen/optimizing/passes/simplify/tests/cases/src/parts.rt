// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Signed tests of a quotient or a remainder by a number.
use crate::{report, simplified};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, Cond, DivOp, Func, Index, Inst, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

/// Divides its argument, and traps if the low bits of the result stand so to the number.
fn traps_if(f: &mut Func, op: DivOp, by: u64, w: Width, cond: Cond, n: u64) {
    build::clear(f);
    let [src, dst] = [0; 2].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, src);
    f.params = support::run::from(0, 1);
    let [entry, yes, no] = [0; 3].map(|_| build::label(f));
    build::start(f, entry);
    let (s, lhs, rhs) = (Size::S32, reg(src), imm(by));
    let line = Inst::Div {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    let (lhs, rhs) = (reg(dst), imm(n));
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
    let (div, rem) = (DivOp::SignedDiv, DivOp::SignedRem);
    let (byte, word) = (Width::W8, Width::W32);
    // The least number over 3, and one less.
    let (third, past) = (0xd555_5556, 0xd555_5555);
    for (name, op, by, w, cond, n, traps) in [
        (
            "a third is above this",
            div,
            3,
            word,
            Cond::Slt,
            past,
            false,
        ),
        (
            "the least number gives this",
            div,
            3,
            word,
            Cond::Sle,
            third,
            true,
        ),
        (
            "a remainder is below its divisor",
            rem,
            100,
            byte,
            Cond::Sgt,
            99,
            false,
        ),
        ("and may be one less", rem, 100, byte, Cond::Sge, 99, true),
        (
            "one by 200 wraps in a byte",
            rem,
            200,
            byte,
            Cond::Slt,
            0x90,
            true,
        ),
    ] {
        traps_if(t.function, op, by, w, cond, n);
        let is_done = simplified(t, false);
        let f = &t.function;
        let mut blocks = f.blocks[..f.nblocks].iter();
        let found = blocks.any(|block| matches!(block.term, Term::Stuck));
        report(name, is_done && found == traps);
    }
}
