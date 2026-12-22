// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Masks of tests on bytes, in Mid written by hand, and the near misses that stay as they are.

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
enum Miss {
    None,
    /// One test reads a byte that lies elsewhere.
    Place,
    /// One test asks something else.
    Test,
    /// A store comes between the loads.
    Store,
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs) = (Size::S32, reg(lhs));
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

/// The test of byte `k`, but for the miss, which is at byte 5.
fn test_of(f: &mut Func, k: i32, cond: Cond, rhs: Operand, miss: Miss) -> Test {
    let (w, dst) = (Width::W8, build::fresh(f, Class::Int));
    let is_missed = k == 5;
    if is_missed && matches!(miss, Miss::Store) {
        let (addr, src) = (at(2), imm(9));
        build::push(f, Inst::Store { w, addr, src });
    }
    let addr = at(if is_missed && matches!(miss, Miss::Place) {
        40
    } else {
        k
    });
    build::push(f, Inst::Load { w, dst, addr });
    let other = is_missed && matches!(miss, Miss::Test);
    Test::Int {
        cond: if other { Cond::Ugt } else { cond },
        w,
        lhs: reg(dst),
        rhs,
    }
}

/// Returns a mask of `count` tests, whose bits are flags that were shifted or, with `picks`,
/// selects of the mask with the bit.
fn mask(f: &mut Func, count: i32, picks: bool, miss: Miss) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let mut all = bin(f, BinOp::And, TAG, imm(0));
    for k in 0..count {
        let dst = build::fresh(f, Class::Int);
        if picks {
            let test = test_of(f, k, Cond::Ult, imm(33), miss);
            let (yes, no) = (reg(bin(f, BinOp::Or, all, imm(1 << k))), reg(all));
            build::push(f, Inst::Select { test, dst, yes, no });
            all = dst;
        } else {
            let test = test_of(f, k, Cond::Eq, reg(TAG), miss);
            build::push(f, Inst::Set { test, dst });
            let placed = bin(f, BinOp::Shl, dst, imm(k as u64));
            all = bin(f, BinOp::Or, all, reg(placed));
        }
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
    lanes::add(&mut machine, LaneOp::Test { cond: Cond::Uge }, Width::W8);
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

fn case(t: &mut Tables, name: &str, count: i32, picks: bool, miss: Miss, wanted: u32) {
    mask(t.function, count, picks, miss);
    let holds = tops(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "sixteen flags", 16, false, Miss::None, 1);
        case(t, "twelve flags", 12, false, Miss::None, 1);
        case(t, "thirty-two selects", 32, true, Miss::None, 2);
        case(t, "four flags stay", 4, false, Miss::None, 0);
        case(t, "a byte elsewhere stays", 16, false, Miss::Place, 0);
        case(t, "another test stays", 16, true, Miss::Test, 0);
        case(t, "a store between stays", 16, false, Miss::Store, 0);
    }
}
