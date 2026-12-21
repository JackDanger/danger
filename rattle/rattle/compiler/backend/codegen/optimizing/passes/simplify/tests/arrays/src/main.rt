// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short loops over local arrays, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn at(base: Base, index: Index, disp: i32) -> Addr {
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

/// Copies two arrays of `len` bytes to the frame, xors them into a third, and copies that out.
fn xor(f: &mut Func, len: u32) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    f.area = 3 * len;
    let (entry, body, after) = (build::label(f), build::label(f), build::label(f));
    let (counter, w) = (build::fresh(f, Class::Int), Width::W8);

    build::start(f, entry);
    let from = at(Base::Reg { reg: FROM }, Index::None, 0);
    copy(f, at(Base::Area, Index::None, 0), from, 2 * len);
    let (dst, src) = (counter, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    let index = Index::Scaled {
        reg: counter,
        scale: Scale::X1,
    };
    let (left, right) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    for (dst, disp) in [(left, 0), (right, len as i32)] {
        let addr = at(Base::Area, index, disp);
        build::push(f, Inst::Load { w, dst, addr });
    }
    bin(f, BinOp::Xor, left, left, reg(right));
    let (addr, src) = (at(Base::Area, index, 2 * len as i32), reg(left));
    build::push(f, Inst::Store { w, addr, src });
    bin(f, BinOp::Add, counter, counter, imm(1));
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(counter),
        rhs: imm(len as u64),
    };
    let (yes, no) = (body, after);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, after);
    let result = at(Base::Area, Index::None, 2 * len as i32);
    copy(f, at(Base::Reg { reg: TO }, Index::None, 0), result, len);
    let values = support::run::EMPTY;
    build::end(f, after, Term::Return { values });
}

/// Fills an array of the frame, with the count that is left and the place to write in the frame too.
fn fill(f: &mut Func, len: u32) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = support::run::from(0, 1);
    f.area = 16 + len;
    let (entry, body, after) = (build::label(f), build::label(f), build::label(f));
    let (left, place) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let (count, next) = (
        at(Base::Area, Index::None, 0),
        at(Base::Area, Index::None, 8),
    );
    let (w, array) = (Width::W64, at(Base::Area, Index::None, 16));

    build::start(f, entry);
    let (dst, addr) = (place, array);
    build::push(f, Inst::Lea { dst, addr });
    for (addr, src) in [(count, imm(len as u64)), (next, reg(place))] {
        build::push(f, Inst::Store { w, addr, src });
    }
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    let (to, byte) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    for (dst, addr) in [(left, count), (to, next)] {
        build::push(f, Inst::Load { w, dst, addr });
    }
    let index = Index::Scaled {
        reg: left,
        scale: Scale::X8,
    };
    let (dst, addr) = (byte, at(Base::Reg { reg: FROM }, index, 0));
    let narrow = Width::W8;
    build::push(
        f,
        Inst::Load {
            w: narrow,
            dst,
            addr,
        },
    );
    let (addr, src) = (at(Base::Reg { reg: to }, Index::None, 0), reg(byte));
    build::push(
        f,
        Inst::Store {
            w: narrow,
            addr,
            src,
        },
    );
    bin(f, BinOp::Add, to, to, imm(1));
    bin(f, BinOp::Sub, left, left, imm(1));
    for (addr, src) in [(count, reg(left)), (next, reg(to))] {
        build::push(f, Inst::Store { w, addr, src });
    }
    let test = Test::Int {
        cond: Cond::Ne,
        w,
        lhs: reg(left),
        rhs: imm(0),
    };
    let (yes, no) = (body, after);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, after);
    copy(f, at(Base::Reg { reg: FROM }, Index::None, 0), array, len);
    let values = support::run::EMPTY;
    build::end(f, after, Term::Return { values });
}

/// How many lines load one byte once the function is simplified, if every step passed its check.
fn byte_loads(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: true,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 16000,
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
        count += matches!(f.insts[row], Inst::Load { w: Width::W8, .. }) as u32;
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, len: u32, wanted: u32) {
    xor(t.function, len);
    show(t, name, wanted);
}

fn show(t: &mut Tables, name: &str, wanted: u32) {
    let holds = byte_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "sixteen bytes go by lanes", 16, 0);
        case(t, "thirty-two bytes go by lanes", 32, 0);
        case(t, "twelve bytes are unrolled", 12, 24);
        fill(t.function, 4);
        show(t, "a count in the frame is followed", 4);
    }
}
