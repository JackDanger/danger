// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cut of a single that came in a register goes where nothing reads the upper half.

use crate::Run;
use crate::floats::loaded;
use crate::lines::{at, bin, done, give, local, open, set, store};
use ids::{Class, FnId};
use machine::{Float, Width};
use mid::{BinOp, FloatOp, Func, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const GIVEN: Reg = Reg { id: 1 };

#[derive(Clone, Copy)]
enum Use {
    Stored { w: Width },
    Returned,
    Passed,
    /// Returned as lowering returns a single.
    Sent,
}

fn zip(f: &mut Func, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let line = Inst::Lanes {
        op: LaneOp::Vector {
            op: VectorOp::ZipLow,
        },
        w: Width::W32,
        dst,
        lhs: reg(lhs),
        rhs,
    };
    build::push(f, line);
    dst
}

fn call(f: &mut Func, word: Reg) {
    let first = f.noperands;
    build::push_operand(f, reg(word));
    let line = Inst::Call {
        callee: FnId { id: 0 },
        args: support::run::from(first, first + 1),
        results: support::run::from(0, 0),
    };
    build::push(f, line);
}

fn squared(f: &mut Func, by: Use) {
    let entry = open(f, 2);
    f.classes[GIVEN.id as usize] = Class::Float;
    let single = zip(f, GIVEN, imm(0));
    let dst = build::fresh(f, Class::Float);
    let square = Inst::FloatBin {
        op: FloatOp::Mul,
        f: Float::F32,
        dst,
        lhs: single,
        rhs: single,
    };
    build::push(f, square);
    match by {
        Use::Stored { w } => store(f, w, at(PLACE, 0), reg(dst)),
        Use::Returned => return give(f, entry, reg(dst)),
        Use::Passed => call(f, dst),
        Use::Sent => {
            let any = build::fresh(f, Class::Float);
            build::push(f, Inst::Havoc { dst: any });
            let sent = zip(f, dst, reg(any));
            return give(f, entry, reg(sent));
        }
    }
    done(f, entry);
}

fn cuts(f: &Func) -> bool {
    f.insts[..f.ninsts].iter().any(|line| {
        matches!(
            *line,
            Inst::Lanes {
                rhs: Operand::Imm { bits: 0 },
                ..
            }
        )
    })
}

fn has_havoc(f: &Func) -> bool {
    let mut lines = f.insts[..f.ninsts].iter();
    lines.any(|line| matches!(*line, Inst::Havoc { .. }))
}

/// Both halves of a sum on lanes, stored side by side from a general register.
fn stored_halves(f: &mut Func) {
    let entry = open(f, 1);
    let (x, sum) = (loaded(f, 0), build::fresh(f, Class::Float));
    let line = Inst::Lanes {
        op: LaneOp::Float { op: FloatOp::Add },
        w: Width::W32,
        dst: sum,
        lhs: reg(x),
        rhs: reg(x),
    };
    build::push(f, line);
    let (word, high) = (local(f), local(f));
    set(f, word, reg(sum));
    bin(f, BinOp::Shr, high, reg(word), imm(32));
    store(f, Width::W32, at(PLACE, 8), reg(word));
    store(f, Width::W32, at(PLACE, 12), reg(high));
    done(f, entry);
}

fn stores(f: &Func) -> usize {
    let lines = f.insts[..f.ninsts].iter();
    lines
        .filter(|line| matches!(**line, Inst::Store { .. }))
        .count()
}

pub fn cases(r: &mut Run) {
    stored_halves(&mut r.f);
    assert!(stores(r.simplified(false)) == 1);
    for (by, stays) in [
        (Use::Stored { w: Width::W32 }, false),
        (Use::Stored { w: Width::W64 }, true),
        (Use::Returned, true),
        (Use::Passed, true),
        (Use::Sent, false),
    ] {
        squared(&mut r.f, by);
        let f = r.simplified(false);
        assert!(cuts(f) == stays && !has_havoc(f));
    }
    // A function that isn't simplified keeps its cut, and sends its word as it is.
    squared(&mut r.f, Use::Sent);
    simplify::drop_blanks(r.f, r.s);
    assert!(cuts(r.f) && !has_havoc(r.f));
}
