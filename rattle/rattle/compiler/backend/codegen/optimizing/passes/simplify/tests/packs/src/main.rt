// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on neighboring doubles, in Mid written by hand, and the near misses that stay apart.

use ids::Class;
use machine::{Float, Size, Width};
use mid::{Addr, Base, BinOp, FloatOp, Func, Index, Inst, LaneOp, Reg, Term};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    /// All loads come before the stores.
    LoadsFirst,
    /// Each word is stored before the next is loaded, through the same register.
    InPlace,
    /// The same through another register, which may point to the same bytes.
    Aliased,
    /// The address of each word comes from the word that was stored last.
    Chased,
    /// As the first, and one more line reads the second product alone.
    ReadAlone,
}

fn at(base: Reg, disp: i32) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp,
    }
}

fn load(f: &mut Func, class: Class, addr: Addr) -> Reg {
    let (w, dst) = (Width::W64, build::fresh(f, class));
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn float(f: &mut Func, op: FloatOp, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let line = Inst::FloatBin {
        op,
        f: Float::F64,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    dst
}

fn worked(f: &mut Func, base: Reg, k: i32) -> Reg {
    let (x, y) = (at(base, 8 * k), at(base, 64 + 8 * k));
    let (x, y) = (load(f, Class::Float, x), load(f, Class::Float, y));
    let product = float(f, FloatOp::Mul, x, y);
    float(f, FloatOp::Add, product, y)
}

fn store(f: &mut Func, base: Reg, k: i32, word: Reg) {
    let (w, addr, src) = (Width::W64, at(base, 8 * k), reg(word));
    build::push(f, Inst::Store { w, addr, src });
}

/// An address that depends on the bits of the last word stored.
fn chased(f: &mut Func, k: i32) -> Reg {
    let bits = load(f, Class::Int, at(FROM, 8 * k - 8));
    let dst = build::fresh(f, Class::Int);
    let line = Inst::Bin {
        op: BinOp::And,
        s: Size::S64,
        dst,
        lhs: reg(bits),
        rhs: imm(0xffff_fff8),
    };
    build::push(f, line);
    dst
}

fn four(f: &mut Func, order: Order) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let mut words = [FROM; 4];
    for k in 0..4 {
        let base = match order {
            Order::Chased => chased(f, k),
            _ => FROM,
        };
        words[k as usize] = worked(f, base, k);
        match order {
            Order::LoadsFirst | Order::ReadAlone => {}
            Order::InPlace | Order::Chased => store(f, FROM, k, words[k as usize]),
            Order::Aliased => store(f, TO, k, words[k as usize]),
        }
    }
    if let Order::ReadAlone = order {
        let (x, y) = (at(FROM, 8), at(FROM, 72));
        let (x, y) = (load(f, Class::Float, x), load(f, Class::Float, y));
        let product = float(f, FloatOp::Mul, x, y);
        let square = float(f, FloatOp::Mul, product, product);
        store(f, TO, 8, square);
    }
    if let Order::LoadsFirst | Order::ReadAlone = order {
        for k in 0..4 {
            store(f, TO, k, words[k as usize]);
        }
    }
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, entry, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, order: Order, apart: u32) {
    four(t.function, order);
    let effort = Effort {
        unrolls: false,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 0,
    };
    let mut machine = lanes::NONE;
    for op in [FloatOp::Add, FloatOp::Mul] {
        lanes::add(&mut machine, LaneOp::Float { op }, Width::W64);
    }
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
        count += matches!(f.insts[row], Inst::FloatBin { .. }) as u32;
    }
    let holds = matches!(outcome, Outcome::Ok) && count == apart;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "loads first", Order::LoadsFirst, 0);
        case(t, "in place", Order::InPlace, 0);
        case(t, "a store through another register", Order::Aliased, 8);
        case(t, "an address from a stored word", Order::Chased, 8);
        case(t, "a word that is also read alone", Order::ReadAlone, 1);
    }
}
