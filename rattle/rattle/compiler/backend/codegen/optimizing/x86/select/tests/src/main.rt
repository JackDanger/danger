// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which instructions selection takes, on Mid written by hand. Words come from the function's area.

use ids::{Class, FnId, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use x64::{AluOp, Imm, Op, Rm, ThreeOp};

fn at(disp: i32) -> Addr {
    let (base, index) = (Base::Area, Index::None);
    Addr { base, index, disp }
}

fn load(f: &mut Func, w: Width, disp: i32) -> Reg {
    let (dst, addr) = (build::fresh(f, Class::Int), at(disp));
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn store(f: &mut Func, disp: i32, src: Operand) {
    let (w, addr) = (Width::W64, at(disp));
    build::push(f, Inst::Store { w, addr, src });
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let line = Inst::Bin {
        op,
        s: Size::S64,
        dst,
        lhs: reg(lhs),
        rhs,
    };
    build::push(f, line);
    dst
}

fn open(f: &mut Func) {
    build::clear(f);
    let entry = build::label(f);
    build::start(f, entry);
}

/// Ends the entry with the test. One way stores what is kept.
fn close(f: &mut Func, cond: Cond, w: Width, lhs: Reg, rhs: Operand, kept: &[Reg]) {
    let (yes, no) = (build::label(f), build::label(f));
    let test = Test::Int {
        cond,
        w,
        lhs: reg(lhs),
        rhs,
    };
    build::end(f, Label { id: 0 }, Term::Branch { test, yes, no });
    let values = support::run::EMPTY;
    build::start(f, yes);
    for k in 0..kept.len() {
        store(f, 64 + 8 * k as i32, reg(kept[k]));
    }
    build::end(f, yes, Term::Return { values });
    build::start(f, no);
    store(f, 64, imm(0));
    build::end(f, no, Term::Return { values });
}

/// Compares a byte, or 64 bits, at 32 bits.
fn loaded(f: &mut Func, from: Width, cond: Cond, number: u64) {
    open(f);
    let word = load(f, from, 0);
    close(f, cond, Width::W32, word, imm(number), &[]);
}

fn extended(f: &mut Func, cond: Cond, number: u64) {
    open(f);
    let (src, dst) = (load(f, Width::W64, 0), build::fresh(f, Class::Int));
    let from = Width::W8;
    build::push(f, Inst::Zext { from, dst, src });
    close(f, cond, Width::W32, dst, imm(number), &[src]);
}

fn against(f: &mut Func, cond: Cond, w: Width, number: u64) {
    open(f);
    let word = load(f, Width::W64, 0);
    close(f, cond, w, word, imm(number), &[word]);
}

/// Takes some bits of the word, or of another, from the word.
fn less_part(f: &mut Func, of_itself: bool) {
    open(f);
    let (word, other) = (load(f, Width::W64, 0), load(f, Width::W64, 8));
    let part = bin(f, BinOp::And, if of_itself { word } else { other }, imm(7));
    let rest = bin(f, BinOp::Sub, word, reg(part));
    close(f, Cond::Eq, Width::W64, other, imm(3), &[word, part, rest]);
}

/// Compares a sum with one of its terms, or with another word.
fn sum(f: &mut Func, with_term: bool) {
    open(f);
    let (a, b, other) = (
        load(f, Width::W64, 0),
        load(f, Width::W64, 8),
        load(f, Width::W64, 16),
    );
    let total = bin(f, BinOp::Add, a, reg(b));
    let bound = reg(if with_term { a } else { other });
    close(f, Cond::Ult, Width::W64, total, bound, &[a, b, total]);
}

fn name(op: Op) -> &'static str {
    match op {
        Op::AluImm {
            op: AluOp::Cmp,
            imm: Imm::I8 { .. },
            dst: Rm::Mem { .. },
        } => " cmp8-memory",
        Op::AluImm {
            op: AluOp::Cmp,
            imm: Imm::I8 { .. },
            ..
        } => " cmp8",
        Op::AluImm { op: AluOp::Cmp, .. } => " cmp",
        Op::Alu { op: AluOp::Cmp, .. } | Op::AluTo { op: AluOp::Cmp, .. } => " cmp",
        Op::Alu { op: AluOp::Add, .. } => " add",
        Op::Alu { op: AluOp::Sub, .. } => " sub",
        Op::Three {
            op: ThreeOp::Andn,
            ..
        } => " andn",
        Op::Test { .. } => " test",
        Op::Movzx { .. } => " movzx",
        Op::Const { .. } => " number",
        Op::Lea { .. } => " lea",
        _ => "",
    }
}

fn show(t: &mut Tables, case: &str) {
    let (back, itself) = (&mut t.back, FnId { id: 0 });
    let outcome = x64_select::select(
        true,
        t.function,
        itself,
        t.signatures,
        back.selected,
        back.select,
    );
    if !matches!(outcome, Outcome::Ok) {
        return println!("{}: refused", case);
    }
    let mut names = String::new();
    for b in 0..back.selected.nblocks {
        let rows = back.selected.blocks[b].insts;
        for row in rows.first..rows.first + rows.len {
            if let wide_x64_low::Inst::Op { op } = back.selected.insts[row as usize] {
                names.push_str(name(op));
            }
        }
    }
    println!("{}:{}", case, names);
}

fn main() {
    let Some(mut tables) = o3_worker::zeroed::tables() else {
        return;
    };
    let t = &mut tables.passes;
    loaded(t.function, Width::W8, Cond::Eq, 5);
    show(t, "a loaded byte");
    loaded(t.function, Width::W8, Cond::Ult, 256);
    show(t, "a loaded byte and a longer number");
    loaded(t.function, Width::W8, Cond::Slt, 200);
    show(t, "a loaded byte, signed");
    loaded(t.function, Width::W64, Cond::Eq, 5);
    show(t, "the low half of a load");
    extended(t.function, Cond::Ugt, 5);
    show(t, "an extended byte");
    extended(t.function, Cond::Ugt, 300);
    show(t, "an extended byte and a longer number");
    extended(t.function, Cond::Ugt, 127);
    show(t, "the sign of an extended byte");
    against(t.function, Cond::Ugt, Width::W64, u64::MAX / 2);
    show(t, "above the middle");
    against(t.function, Cond::Ult, Width::W64, u64::MAX / 2 + 1);
    show(t, "below the middle");
    against(t.function, Cond::Uge, Width::W64, u64::MAX / 2);
    show(t, "from one before the middle");
    against(t.function, Cond::Ule, Width::W64, 0x7FFF_FFFF);
    show(t, "the middle of another width");
    less_part(t.function, true);
    show(t, "less its own bits");
    less_part(t.function, false);
    show(t, "less the bits of another");
    sum(t.function, true);
    show(t, "a sum tested for a carry");
    sum(t.function, false);
    show(t, "a sum tested against another");
}
