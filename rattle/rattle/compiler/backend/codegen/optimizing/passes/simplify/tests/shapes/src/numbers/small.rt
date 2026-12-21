// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Signed bytes that tests or masks hold to a few numbers.
use crate::Run;
use crate::lines::{at, bin, branch, give, local, open, store, stores_number, words};
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const GIVEN: Reg = Reg { id: 1 };

const MARK: u64 = 0x5eed;

fn bytes(cond: Cond, lhs: Reg, rhs: Operand) -> Test {
    let (w, lhs) = (Width::W8, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Ends the block with a check, whose failure leaves a mark.
fn check(f: &mut Func, from: Label, fails: Test, value: Reg) {
    let (bad, good) = (build::label(f), build::label(f));
    branch(f, from, fails, bad, good);
    build::start(f, bad);
    store(f, Width::W64, at(PLACE, 0), imm(MARK));
    give(f, bad, imm(0));
    build::start(f, good);
    give(f, good, reg(value));
}

/// Extends a byte that lies from `least` to 7, and checks it as an index.
fn extends(f: &mut Func, least: u64) {
    let entry = open(f, 2);
    let (above, inside, out) = (build::label(f), build::label(f), build::label(f));
    branch(f, entry, bytes(Cond::Sge, GIVEN, imm(least)), above, out);
    build::start(f, above);
    store(f, Width::W8, at(PLACE, 8), imm(1));
    branch(f, above, bytes(Cond::Slt, GIVEN, imm(8)), inside, out);
    build::start(f, out);
    give(f, out, imm(1));
    build::start(f, inside);
    let (from, to, dst, src) = (Width::W8, Size::S64, local(f), GIVEN);
    build::push(f, Inst::Sext { from, to, dst, src });
    check(f, inside, words(Cond::Uge, dst, imm(8)), dst);
}

/// Adds 1 to some bits of the byte, and checks for overflow.
fn steps(f: &mut Func, mask: u64) {
    let entry = open(f, 2);
    let (part, dst) = (local(f), local(f));
    bin(f, BinOp::And, part, reg(GIVEN), imm(mask));
    let (op, s, lhs, rhs) = (BinOp::Add, Size::S32, reg(part), imm(1));
    build::push(
        f,
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
    check(f, entry, bytes(Cond::Slt, dst, reg(part)), dst);
}

pub fn cases(r: &mut Run) {
    for (least, stays) in [(0, false), (255, true)] {
        extends(&mut r.f, least);
        assert!(stores_number(r.simplified(false), MARK) == stays);
    }
    for (mask, stays) in [(7, false), (127, true)] {
        steps(&mut r.f, mask);
        assert!(stores_number(r.simplified(false), MARK) == stays);
    }
}
