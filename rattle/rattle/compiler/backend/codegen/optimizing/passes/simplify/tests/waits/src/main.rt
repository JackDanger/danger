// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies whose loads would wait for narrower stores, in Mid written by hand.

use ids::{Class, FnId};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const TO: Reg = Reg { id: 0 };

fn at(base: Base, disp: i32) -> Addr {
    let index = Index::None;
    Addr { base, index, disp }
}

fn copy(f: &mut Func, dst: Addr, src: Addr, len: u32) {
    let apart = true;
    let line = Inst::Copy {
        dst,
        src,
        len,
        apart,
    };
    build::push(f, line);
}

/// Lends the frame from `lent` on to a call, and copies `len` bytes out of its start by way of
/// another place in it.
fn copies_result(f: &mut Func, lent: i32, len: u32) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = run::from(0, 1);
    f.area = 512;
    let entry = build::label(f);
    build::start(f, entry);
    let (dst, addr) = (build::fresh(f, Class::Int), at(Base::Area, lent));
    build::push(f, Inst::Lea { dst, addr });
    build::push_operand(f, reg(dst));
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: run::from(0, 1),
        results: run::EMPTY,
    };
    build::push(f, call);
    copy(f, at(Base::Area, 128), at(Base::Area, 0), len);
    build::push(f, call);
    copy(f, at(Base::Reg { reg: TO }, 0), at(Base::Area, 128), len);
    let values = run::EMPTY;
    build::end(f, entry, Term::Return { values });
}

/// Sets words of a value of 192 bytes, one in each of so many batches, and copies it so far up.
fn sets_and_moves(f: &mut Func, words: i32, distance: i32) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = run::from(0, 1);
    let entry = build::label(f);
    build::start(f, entry);
    let base = Base::Reg { reg: TO };
    for k in 0..words {
        let (w, addr, src) = (Width::W64, at(base, 8 + 64 * k), reg(TO));
        build::push(f, Inst::Store { w, addr, src });
    }
    let line = Inst::Copy {
        dst: at(base, distance),
        src: at(base, 0),
        len: 192,
        apart: false,
    };
    build::push(f, line);
    let values = run::EMPTY;
    build::end(f, entry, Term::Return { values });
}

/// Fills two words of the frame on either way of a branch, by lanes or by numbers, and copies them
/// out long after the join.
fn copies_joined(f: &mut Func, by_lanes: bool) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = run::from(0, 1);
    f.area = 16;
    let (entry, after) = (build::label(f), build::label(f));
    let ways = [build::label(f), build::label(f)];
    build::start(f, entry);
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(TO),
        rhs: imm(4096),
    };
    let (yes, no) = (ways[0], ways[1]);
    build::end(f, entry, Term::Branch { test, yes, no });
    for (way, op) in [(yes, BinOp::Add), (no, BinOp::Mul)] {
        build::start(f, way);
        let class = if by_lanes { Class::Float } else { Class::Int };
        let words = [build::fresh(f, class), build::fresh(f, class)];
        let w = Width::W64;
        for k in 0..2 {
            let (dst, addr) = (words[k], at(Base::Reg { reg: TO }, 32 + 8 * k as i32));
            build::push(f, Inst::Load { w, dst, addr });
        }
        for dst in words {
            build::push(f, squared(dst, op, by_lanes));
        }
        for k in 0..2 {
            let (addr, src) = (at(Base::Area, 8 * k as i32), reg(words[k]));
            build::push(f, Inst::Store { w, addr, src });
        }
        build::end(f, way, Term::Jump { to: after });
    }
    build::start(f, after);
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: run::EMPTY,
        results: run::EMPTY,
    };
    for _ in 0..64 {
        build::push(f, call);
    }
    copy(f, at(Base::Reg { reg: TO }, 0), at(Base::Area, 0), 16);
    let values = run::EMPTY;
    build::end(f, after, Term::Return { values });
}

/// Lends the frame to a call, then squares the lanes of so many of its words and stores them.
fn squares_result(f: &mut Func, words: u32) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = run::from(0, 1);
    f.area = 64;
    let entry = build::label(f);
    build::start(f, entry);
    let (dst, addr) = (build::fresh(f, Class::Int), at(Base::Area, 0));
    build::push(f, Inst::Lea { dst, addr });
    build::push_operand(f, reg(dst));
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: run::from(0, 1),
        results: run::EMPTY,
    };
    build::push(f, call);
    let (w, first) = (Width::W64, f.nregs as u32);
    for k in 0..words {
        let (dst, addr) = (build::fresh(f, Class::Float), at(Base::Area, 8 * k as i32));
        build::push(f, Inst::Load { w, dst, addr });
    }
    for k in 0..words {
        build::push(f, squared(Reg { id: first + k }, BinOp::Add, true));
    }
    for k in 0..words {
        let addr = at(Base::Reg { reg: TO }, 8 * k as i32);
        let src = reg(Reg { id: first + k });
        build::push(f, Inst::Store { w, addr, src });
    }
    let values = run::EMPTY;
    build::end(f, entry, Term::Return { values });
}

fn squared(dst: Reg, op: BinOp, by_lanes: bool) -> Inst {
    let (lhs, rhs) = (reg(dst), reg(dst));
    if by_lanes {
        let (op, w) = (LaneOp::Each { op }, Width::W16);
        return Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        };
    }
    let s = Size::S64;
    Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    }
}

/// How many lines will load 16 bytes or more at once, if every step passed its check.
fn wide_loads(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: false,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        x64_select::lane_set(),
    );
    let f = &*t.function;
    let mut count = 0;
    for row in 0..f.ninsts {
        count += match f.insts[row] {
            Inst::Copy { .. } => 1,
            Inst::Load { dst, .. } => (f.classes[dst.id as usize] == Class::Low) as u32,
            _ => 0,
        };
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, lent: i32, len: u32, wanted: u32) {
    copies_result(t.function, lent, len);
    let holds = wide_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn joined_case(t: &mut Tables, name: &str, by_lanes: bool, wanted: u32) {
    copies_joined(&mut t.function, by_lanes);
    let holds = wide_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn lanes_case(t: &mut Tables, name: &str, words: u32, wanted: u32) {
    squares_result(&mut t.function, words);
    let holds = wide_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn set_case(t: &mut Tables, name: &str, words: i32, distance: i32, wanted: u32) {
    sets_and_moves(&mut t.function, words, distance);
    let holds = wide_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a result and its copy go by words", 0, 48, 0);
        case(
            t,
            "a longer result goes by words just after the call",
            0,
            96,
            1,
        );
        case(t, "a long result goes whole", 0, 136, 2);
        case(t, "bytes that were not lent go whole", 256, 48, 2);
        joined_case(t, "words of lanes are loaded as one", true, 3);
        joined_case(t, "numbers are loaded apart", false, 0);
        lanes_case(t, "two fields of a result are loaded apart", 2, 0);
        lanes_case(t, "four words of a result are loaded in pairs", 4, 2);
        set_case(t, "the batch with a new word goes by words", 1, 192, 6);
        set_case(t, "not where the ranges overlap", 1, 191, 1);
        set_case(t, "nor where two batches have one", 2, 192, 1);
    }
}
