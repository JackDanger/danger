// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// More loops over items, and a lane that is spread.
use crate::items::{adds_in_place, apply, close, done, field, has, open, widened};
use crate::report;
use ids::Class;
use machine::{Float, Size, Width};
use mid::{BinOp, FloatOp, Func, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use support::word;

fn loaded(f: &mut Func, class: Class, w: Width, disp: u32) -> Reg {
    let (dst, addr) = (build::fresh(f, class), field(disp));
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn store(f: &mut Func, w: Width, disp: u32, word: Reg) {
    let (addr, src) = (field(disp), reg(word));
    build::push(f, Inst::Store { w, addr, src });
}

/// Adds a parameter to each of four bytes, and `last` to the last.
fn raises(f: &mut Func, last: u32) {
    let blocks = open(f);
    for k in 0..4 {
        let byte = loaded(f, Class::Int, Width::W8, k);
        let id = if k == 3 { last } else { 2 };
        apply(f, BinOp::Add, Size::S32, byte, reg(Reg { id }));
        store(f, Width::W8, k, byte);
    }
    close(f, blocks, 4);
    done(f, blocks[2]);
}

/// Moves each word of an item one place round.
fn turns(f: &mut Func, words: u32) {
    let blocks = open(f);
    let first = f.nregs as u32;
    for k in 0..words {
        loaded(f, Class::Int, Width::W64, 8 * ((k + 1) % words));
    }
    for k in 0..words {
        store(f, Width::W64, 8 * k, Reg { id: first + k });
    }
    close(f, blocks, 8 * words as u64);
    done(f, blocks[2]);
}

/// The most loads that a block makes before its first store.
fn loads_first(f: &Func) -> u32 {
    let mut most = 0;
    for b in 0..f.nblocks {
        let (mut loads, mut stored) = (0, false);
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            stored |= matches!(f.insts[row as usize], Inst::Store { .. });
            loads += (!stored && matches!(f.insts[row as usize], Inst::Load { .. })) as u32;
        }
        most = most.max(loads);
    }
    most
}

/// Sums the squares of bytes with a sign.
fn squares(f: &mut Func) {
    let (blocks, sum) = (open(f), Reg { id: 2 });
    let src = loaded(f, Class::Int, Width::W8, 0);
    let (from, to, dst) = (Width::W8, Size::S32, build::fresh(f, Class::Int));
    build::push(f, Inst::Sext { from, to, dst, src });
    apply(f, BinOp::Mul, Size::S32, dst, reg(dst));
    apply(f, BinOp::Add, Size::S32, sum, reg(dst));
    close(f, blocks, 1);
    store(f, Width::W32, 0, sum);
    done(f, blocks[2]);
}

fn pick(f: &mut Func, low: u8, high: u8, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let line = Inst::Lanes {
        op: LaneOp::Pick { low, high },
        w: Width::W32,
        dst,
        lhs: reg(lhs),
        rhs,
    };
    build::push(f, line);
    dst
}

/// Spreads the upper lane of a word, which a pick has taken.
fn spreads(f: &mut Func) {
    let blocks = open(f);
    let word = loaded(f, Class::Float, Width::W64, 0);
    let upper = pick(f, 1, 2, word, imm(0));
    let both = pick(f, 0, 0, upper, reg(upper));
    store(f, Width::W64, 0, both);
    close(f, blocks, 72);
    done(f, blocks[2]);
}

fn on_floats(f: &mut Func, op: FloatOp, format: Float, dst: Reg, rhs: Reg) {
    let line = Inst::FloatBin {
        op,
        f: format,
        dst,
        lhs: dst,
        rhs,
    };
    build::push(f, line);
}

/// Sums the products of each float and the one 4,096 bytes on.
fn dots(f: &mut Func, format: Float, w: Width) {
    let (blocks, sum) = (open(f), Reg { id: 3 });
    f.classes[3] = Class::Float;
    let (x, y) = (
        loaded(f, Class::Float, w, 0),
        loaded(f, Class::Float, w, 4096),
    );
    on_floats(f, FloatOp::Mul, format, x, y);
    on_floats(f, FloatOp::Add, format, sum, x);
    close(f, blocks, word::bytes(w) as u64);
    store(f, w, 0, sum);
    done(f, blocks[2]);
}

pub fn run(t: &mut Tables) {
    raises(t.function, 2);
    let spread = widened(t) && adds_in_place(t.function);
    report("one register is spread over bytes", spread);
    raises(t.function, 3);
    let parted = widened(t) && !adds_in_place(t.function);
    report("two are not", parted);

    turns(t.function, 2);
    let wide = widened(t) && loads_first(t.function) >= 8;
    report("pairs of words are turned round together", wide);
    turns(t.function, 3);
    let single = widened(t) && loads_first(t.function) < 8;
    report("three words are not", single);

    squares(t.function);
    let pairs = LaneOp::Vector {
        op: VectorOp::MulAdd,
    };
    let summed = widened(t) && has(t.function, pairs);
    report("products of bytes with a sign are summed in pairs", summed);

    spreads(t.function);
    let taken = LaneOp::Pick { low: 1, high: 2 };
    let whole = widened(t) && !has(t.function, taken);
    report("a picked lane is spread from its word", whole);

    let single = (
        Float::F32,
        Width::W32,
        "the products of a sum of f32 share a register",
    );
    let double = (Float::F64, Width::W64, "so do those of f64");
    for (format, w, name) in [single, double] {
        dots(t.function, format, w);
        let products = LaneOp::Float { op: FloatOp::Mul };
        let shared = widened(t) && has(t.function, products);
        report(name, shared);
    }
}
