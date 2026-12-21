// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop over items of two words, which it multiplies.

use crate::products::{COUNT, ITEMS, bin};
use ids::Class;
use machine::{Float, Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, FloatOp, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const TO: Reg = Reg { id: 2 };

fn word(base: Reg, at: Reg, disp: i32) -> Addr {
    let (reg, scale) = (at, Scale::X8);
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled { reg, scale },
        disp,
    }
}

/// Stores the product of the two words of each item, as floats, or else their `xor`.
pub fn multiplies(f: &mut Func, floats: bool) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, turn, after) = (build::label(f), build::label(f), build::label(f));
    let (at, twice) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let class = if floats { Class::Float } else { Class::Int };
    let (lhs, rhs) = (build::fresh(f, class), build::fresh(f, class));
    let dst = build::fresh(f, class);

    build::start(f, entry);
    let src = imm(0);
    build::push(f, Inst::Move { dst: at, src });
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    bin(f, BinOp::Shl, Size::S64, twice, at, imm(1));
    let w = Width::W64;
    for (dst, disp) in [(lhs, 0), (rhs, 8)] {
        let addr = word(ITEMS, twice, disp);
        build::push(f, Inst::Load { w, dst, addr });
    }
    if floats {
        let line = Inst::FloatBin {
            op: FloatOp::Mul,
            f: Float::F64,
            dst,
            lhs,
            rhs,
        };
        build::push(f, line);
    } else {
        bin(f, BinOp::Xor, Size::S64, dst, lhs, reg(rhs));
    }
    let (addr, src) = (word(TO, at, 0), reg(dst));
    build::push(f, Inst::Store { w, addr, src });
    bin(f, BinOp::Add, Size::S64, at, at, imm(1));
    let test = Test::Int {
        cond: Cond::Ult,
        w,
        lhs: reg(at),
        rhs: reg(COUNT),
    };
    let (yes, no) = (turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });

    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

/// Whether some load fills the low half of a register.
pub fn loads_items(f: &Func) -> bool {
    (0..f.ninsts).any(|row| match f.insts[row] {
        Inst::Load { dst, .. } => f.classes[dst.id as usize] == Class::Low,
        _ => false,
    })
}
