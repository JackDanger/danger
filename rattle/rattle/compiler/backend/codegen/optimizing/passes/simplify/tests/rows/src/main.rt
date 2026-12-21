// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that carry rows of words, in Mid written by hand, and the near misses that stay apart.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const TABLE: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

const OUT: Reg = Reg { id: 2 };

const WORDS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Turn {
    /// Each word takes a word of two rows.
    Joins,
    /// The fourth word says which row comes next.
    Picks,
    /// Each word goes down a chain of shifts.
    Mixes,
    /// Each word is multiplied, which lanes can't do.
    Multiplies,
    /// The turn stores its number where it loads a word.
    Stores,
}

fn word_of(row: Reg, k: usize) -> Addr {
    Addr {
        base: Base::Reg { reg: TABLE },
        index: Index::Scaled {
            reg: row,
            scale: Scale::X8,
        },
        disp: 8 * k as i32,
    }
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let (s, dst, lhs) = (Size::S64, build::fresh(f, Class::Int), reg(lhs));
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

fn joined(f: &mut Func, op: BinOp, word: Reg, addr: Addr) -> Reg {
    let (w, dst) = (Width::W64, build::fresh(f, Class::Int));
    build::push(f, Inst::Load { w, dst, addr });
    bin(f, op, word, reg(dst))
}

fn row_at(f: &mut Func, number: Reg) -> Reg {
    let low = bin(f, BinOp::And, number, imm(255));
    bin(f, BinOp::Shl, low, imm(3))
}

fn worked(f: &mut Func, turn: Turn, word: Reg, rows: [Reg; 2], k: usize) -> Reg {
    let first = joined(f, BinOp::Xor, word, word_of(rows[0], k));
    let mut mixed = joined(f, BinOp::Xor, first, word_of(rows[1], k));
    if turn == Turn::Multiplies {
        mixed = bin(f, BinOp::Mul, mixed, imm(0x1_0001));
    }
    if turn == Turn::Mixes {
        for (op, by) in [
            (BinOp::Shl, 3),
            (BinOp::Shr, 5),
            (BinOp::Shl, 11),
            (BinOp::Shr, 9),
        ] {
            let shifted = bin(f, op, mixed, imm(by));
            mixed = bin(f, BinOp::Xor, mixed, reg(shifted));
        }
    }
    mixed
}

fn carried(f: &mut Func, turn: Turn, len: usize) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let [entry, body, end] = [0; 3].map(|_| build::label(f));
    let words = [0; WORDS].map(|_| build::fresh(f, Class::Int));
    let at = build::fresh(f, Class::Int);
    build::start(f, entry);
    for dst in words.into_iter().chain([at]) {
        build::push(f, Inst::Move { dst, src: imm(1) });
    }
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    let picker = if turn == Turn::Picks { words[3] } else { at };
    let other = bin(f, BinOp::Shr, at, imm(8));
    let rows = [row_at(f, picker), row_at(f, other)];
    let mut next = words;
    for k in 0..len {
        next[k] = worked(f, turn, words[k], rows, k);
    }
    if turn == Turn::Stores {
        for k in [1, 5] {
            let (w, addr, src) = (Width::W64, word_of(rows[0], k), reg(at));
            build::push(f, Inst::Store { w, addr, src });
        }
    }
    for k in 0..len {
        let (dst, src) = (words[k], reg(next[k]));
        build::push(f, Inst::Move { dst, src });
    }
    let src = reg(bin(f, BinOp::Add, at, imm(1)));
    build::push(f, Inst::Move { dst: at, src });
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(at), reg(TURNS));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, body, end);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, end);
    for k in 0..len {
        let (base, index) = (Base::Reg { reg: OUT }, Index::None);
        let (disp, src) = (8 * k as i32, reg(words[k]));
        let addr = Addr { base, index, disp };
        build::push(f, Inst::Store { w, addr, src });
    }
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, end, Term::Return { values });
}

/// `left` is how many lines are to flip bits in general registers, and how many on lanes.
fn case(t: &mut Tables, name: &str, turn: Turn, len: usize, left: (u32, u32)) {
    carried(t.function, turn, len);
    let effort = Effort {
        unrolls: false,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 0,
    };
    let mut machine = lanes::NONE;
    lanes::add(&mut machine, LaneOp::Each { op: BinOp::Xor }, Width::W64);
    for op in [VectorOp::Shl, VectorOp::Shr] {
        lanes::add(&mut machine, LaneOp::Vector { op }, Width::W64);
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
    let mut count = (0, 0);
    for row in 0..f.ninsts {
        match f.insts[row] {
            Inst::Bin { op: BinOp::Xor, .. } => count.0 += 1,
            Inst::Lanes {
                op: LaneOp::Each { .. },
                ..
            } => count.1 += 1,
            _ => {}
        }
    }
    let holds = matches!(outcome, Outcome::Ok) && count == left;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "two rows go to lanes", Turn::Joins, 8, (0, 16));
        case(t, "three words are no row", Turn::Joins, 3, (6, 0));
        case(t, "a word that a turn reads", Turn::Picks, 8, (2, 16));
        case(t, "a long chain from turn to turn", Turn::Mixes, 4, (24, 0));
        case(t, "products", Turn::Multiplies, 8, (16, 0));
        case(t, "stores of single words", Turn::Stores, 8, (16, 0));
    }
}
