// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Like lines on neighboring numbers of 32 bits, in Mid written by hand, and the near misses that
//! stay apart.

use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

const NUMBERS: i32 = 8;

const ROUNDS: u32 = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    /// All loads come before the stores.
    LoadsFirst,
    /// Each number is stored before the next is loaded, through the same register.
    InPlace,
    /// The same through another register, which may point to the same bytes.
    Aliased,
    /// Each number is shifted by a count of its own.
    OwnCounts,
    /// A last sum is of 64 bits, and is stored whole.
    WholeSums,
    /// The same, with each last sum before the next number's lines.
    EarlySums,
}

fn at(base: Reg, disp: i32) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp,
    }
}

fn load(f: &mut Func, addr: Addr) -> Reg {
    let (w, dst) = (Width::W32, build::fresh(f, Class::Int));
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn bin(f: &mut Func, op: BinOp, s: Size, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs: reg(lhs),
        rhs,
    };
    build::push(f, line);
    dst
}

fn worked(f: &mut Func, order: Order, k: i32) -> Reg {
    let (x, y) = (load(f, at(FROM, 4 * k)), load(f, at(FROM, 64 + 4 * k)));
    let count = match order {
        Order::OwnCounts => 1 + k as u64,
        _ => 3,
    };
    let mut mixed = x;
    for _ in 0..ROUNDS {
        let shifted = bin(f, BinOp::Shr, Size::S32, mixed, imm(count));
        let other = bin(f, BinOp::Xor, Size::S32, shifted, reg(y));
        mixed = bin(f, BinOp::Add, Size::S32, other, reg(mixed));
    }
    match order {
        Order::EarlySums => bin(f, BinOp::Add, Size::S64, mixed, reg(FROM)),
        _ => mixed,
    }
}

fn store(f: &mut Func, order: Order, base: Reg, k: i32, number: Reg) {
    let (w, addr) = match order {
        Order::WholeSums | Order::EarlySums => (Width::W64, at(base, 8 * k)),
        _ => (Width::W32, at(base, 4 * k)),
    };
    let src = match order {
        Order::WholeSums => reg(bin(f, BinOp::Add, Size::S64, number, reg(FROM))),
        _ => reg(number),
    };
    build::push(f, Inst::Store { w, addr, src });
}

fn eight(f: &mut Func, order: Order) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let mut numbers = [FROM; NUMBERS as usize];
    for k in 0..NUMBERS {
        numbers[k as usize] = worked(f, order, k);
        match order {
            Order::InPlace => store(f, order, FROM, k, numbers[k as usize]),
            Order::Aliased => store(f, order, TO, k, numbers[k as usize]),
            _ => {}
        }
    }
    if !matches!(order, Order::InPlace | Order::Aliased) {
        for k in 0..NUMBERS {
            store(f, order, TO, k, numbers[k as usize]);
        }
    }
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, entry, Term::Return { values });
}

/// Four numbers that each turn of a loop sums and rotates. The loop is short enough to be unrolled.
fn turned(f: &mut Func) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let [entry, head, turn, end] = [0; 4].map(|_| build::label(f));
    build::start(f, entry);
    let numbers = [0, 1, 2, 3].map(|k| load(f, at(FROM, 4 * k)));
    let keys = [0, 1, 2, 3].map(|k| load(f, at(FROM, 16 + 4 * k)));
    let (turns, src) = (build::fresh(f, Class::Int), imm(0));
    build::push(f, Inst::Move { dst: turns, src });
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(turns), reg(TO));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, turn, end);
    build::end(f, head, Term::Branch { test, yes, no });
    build::start(f, turn);
    let mut mixed = numbers;
    for _ in 1..ROUNDS {
        for k in 0..4 {
            let sum = bin(f, BinOp::Add, Size::S32, mixed[k], reg(keys[k]));
            mixed[k] = bin(f, BinOp::Rol, Size::S32, sum, imm(7));
        }
    }
    for k in 0..4 {
        let (dst, src) = (numbers[k], reg(mixed[k]));
        build::push(f, Inst::Move { dst, src });
    }
    let src = reg(bin(f, BinOp::Add, Size::S64, turns, imm(1)));
    build::push(f, Inst::Move { dst: turns, src });
    build::end(f, turn, Term::Jump { to: head });
    build::start(f, end);
    for k in 0..4 {
        store(f, Order::InPlace, FROM, k as i32, numbers[k]);
    }
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, end, Term::Return { values });
}

/// Loops one after another, each of which mixes four numbers with the items up to `TO`.
fn mixing(f: &mut Func, loops: i32) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let mut here = build::label(f);
    build::start(f, here);
    for nth in 0..loops {
        let [turn, end] = [0; 2].map(|_| build::label(f));
        let numbers = [0, 1, 2, 3].map(|k| load(f, at(TO, 16 * nth + 4 * k)));
        let (place, src) = (build::fresh(f, Class::Int), reg(FROM));
        build::push(f, Inst::Move { dst: place, src });
        build::end(f, here, Term::Jump { to: turn });
        build::start(f, turn);
        let items = [0, 1, 2, 3].map(|k| load(f, at(place, 4 * k)));
        for k in 0..4 {
            let both = bin(f, BinOp::Xor, Size::S32, numbers[k], reg(items[k]));
            let down = bin(f, BinOp::Shr, Size::S32, numbers[k], imm(3));
            let sum = bin(f, BinOp::Add, Size::S32, both, reg(down));
            let up = bin(f, BinOp::Shl, Size::S32, items[k], imm(5));
            let (dst, src) = (numbers[k], reg(bin(f, BinOp::Xor, Size::S32, sum, reg(up))));
            build::push(f, Inst::Move { dst, src });
        }
        let src = reg(bin(f, BinOp::Add, Size::S64, place, imm(16)));
        build::push(f, Inst::Move { dst: place, src });
        let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(place), reg(TO));
        let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, turn, end);
        build::end(f, turn, Term::Branch { test, yes, no });
        build::start(f, end);
        for k in 0..4 {
            store(f, Order::InPlace, TO, 4 * nth + k as i32, numbers[k]);
        }
        here = end;
    }
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, here, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, order: Order, sums: u32) {
    eight(&mut t.function, order);
    check(t, name, BinOp::Add, sums);
}

/// `left` is how many lines of `op` on numbers are to be left.
fn check(t: &mut Tables, name: &str, op: BinOp, left: u32) {
    let effort = Effort {
        unrolls: true,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 16000,
    };
    let mut machine = lanes::NONE;
    for op in [BinOp::Add, BinOp::Xor, BinOp::Or] {
        lanes::add(&mut machine, LaneOp::Each { op }, Width::W32);
    }
    for op in [VectorOp::Shl, VectorOp::Shr] {
        lanes::add(&mut machine, LaneOp::Vector { op }, Width::W32);
    }
    let outcome = simplify(
        &mut t.function,
        &mut t.middle.spare,
        &mut t.middle.saved,
        &mut t.middle.simplify,
        &mut t.equations,
        effort,
        machine,
    );
    let f = &t.function;
    let mut count = 0;
    for row in 0..f.ninsts {
        count += matches!(f.insts[row], Inst::Bin { op: it, .. } if it == op) as u32;
    }
    let holds = matches!(outcome, Outcome::Ok) && count == left;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "loads first", Order::LoadsFirst, 0);
        case(t, "in place", Order::InPlace, 0);
        case(t, "a store through another register", Order::Aliased, 32);
        case(t, "a count for each number", Order::OwnCounts, 32);
        case(t, "a last sum that is stored whole", Order::WholeSums, 8);
        case(t, "a number read before its neighbor", Order::EarlySums, 40);
        turned(&mut t.function);
        check(t, "a long chain from turn to turn", BinOp::Add, 63);
        mixing(&mut t.function, 2);
        check(t, "two loops", BinOp::Xor, 0);
        mixing(&mut t.function, 20);
        check(t, "twenty loops", BinOp::Xor, 0);
    }
}
