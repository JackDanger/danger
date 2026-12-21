// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Masks that move up by one to take each next bit, in Mid written by hand.

use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const BYTES: Reg = Reg { id: 0 };

const TAG: Reg = Reg { id: 1 };

const TOPS: LaneOp = LaneOp::Vector { op: VectorOp::Tops };

#[derive(Clone, Copy, PartialEq, Eq)]
enum Bit {
    Tested,
    /// The lowest bit of the byte.
    Lowest,
    /// The whole byte, which may have other bits.
    Whole,
}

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

fn at(disp: i32) -> Addr {
    Addr {
        base: Base::Reg { reg: BYTES },
        index: Index::None,
        disp,
    }
}

fn bit_of(f: &mut Func, k: i32, bit: Bit) -> Reg {
    let (w, byte) = (Width::W8, build::fresh(f, Class::Int));
    build::push(
        f,
        Inst::Load {
            w,
            dst: byte,
            addr: at(k),
        },
    );
    match bit {
        Bit::Tested => {
            let dst = build::fresh(f, Class::Int);
            let (cond, lhs, rhs) = (Cond::Eq, reg(byte), reg(TAG));
            let test = Test::Int { cond, w, lhs, rhs };
            build::push(f, Inst::Set { test, dst });
            dst
        }
        Bit::Lowest => bin(f, BinOp::And, byte, imm(1)),
        Bit::Whole => byte,
    }
}

fn mask(f: &mut Func, count: i32, bit: Bit) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let mut all = bin(f, BinOp::And, TAG, imm(0));
    for k in (0..count).rev() {
        let next = bit_of(f, k, bit);
        let moved = bin(f, BinOp::Shl, all, imm(1));
        all = bin(f, BinOp::Or, moved, reg(next));
    }
    let first = f.noperands;
    build::push_operand(f, reg(all));
    let values = support::run::from(first, first + 1);
    build::end(f, entry, Term::Return { values });
}

/// How many lines take top bits once the function is simplified, if every step passed its check.
fn tops(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: false,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 0,
    };
    let mut machine = lanes::NONE;
    let op = VectorOp::SpreadLow;
    lanes::add(&mut machine, LaneOp::Vector { op }, Width::W8);
    lanes::add(&mut machine, TOPS, Width::W8);
    lanes::add(&mut machine, LaneOp::Test { cond: Cond::Eq }, Width::W8);
    lanes::add(&mut machine, LaneOp::Each { op: BinOp::And }, Width::W8);
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        machine,
    );
    let f = &*t.function;
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Lanes { op, .. } = f.insts[row] {
            count += lanes::same(op, TOPS) as u32;
        }
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, count: i32, bit: Bit, wanted: u32) {
    mask(t.function, count, bit);
    let holds = tops(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "sixteen tests", 16, Bit::Tested, 1);
        case(t, "sixty-four tests", 64, Bit::Tested, 4);
        case(t, "sixty-four low bits", 64, Bit::Lowest, 4);
        case(t, "whole bytes stay", 16, Bit::Whole, 0);
    }
}
