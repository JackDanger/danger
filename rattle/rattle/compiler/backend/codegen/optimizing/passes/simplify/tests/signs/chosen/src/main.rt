// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lanes and loops that `vector` chooses for short turns, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

#[derive(Clone, Copy)]
enum Turn {
    /// Whether all bytes are below 100.
    AllBelow,
    /// Joins the odd numbers of 32 bits.
    JoinsOdd,
    /// Shifts numbers of 16 bits with their signs by a count from outside.
    Shifts,
}

fn bin(f: &mut Func, op: BinOp, s: Size, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs) = (build::fresh(f, Class::Int), reg(lhs));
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

fn item(f: &mut Func, w: Width, scale: Scale, at: Reg) -> (Reg, Addr) {
    let (base, index) = (Base::Reg { reg: ITEMS }, Index::Scaled { reg: at, scale });
    let addr = Addr {
        base,
        index,
        disp: 0,
    };
    let dst = build::fresh(f, Class::Int);
    build::push(f, Inst::Load { w, dst, addr });
    (dst, addr)
}

/// Writes the turn's work, and returns the sum after it.
fn work(f: &mut Func, turn: Turn, at: Reg, sum: Reg) -> Reg {
    let (w, dst) = (Width::W32, build::fresh(f, Class::Int));
    match turn {
        Turn::AllBelow => {
            let (byte, _) = item(f, Width::W8, Scale::X1, at);
            let (cond, lhs, rhs) = (Cond::Ult, reg(byte), imm(100));
            let test = Test::Int { cond, w, lhs, rhs };
            build::push(f, Inst::Set { test, dst });
            bin(f, BinOp::And, Size::S32, sum, reg(dst))
        }
        Turn::JoinsOdd => {
            let (number, _) = item(f, w, Scale::X4, at);
            let low = bin(f, BinOp::And, Size::S32, number, imm(1));
            let (cond, lhs, rhs) = (Cond::Ne, reg(low), imm(0));
            let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, reg(number), imm(0));
            build::push(f, Inst::Select { test, dst, yes, no });
            bin(f, BinOp::Xor, Size::S32, sum, reg(dst))
        }
        Turn::Shifts => {
            let (w, to) = (Width::W16, Size::S32);
            let (src, addr) = item(f, w, Scale::X2, at);
            build::push(
                f,
                Inst::Sext {
                    from: w,
                    to,
                    dst,
                    src,
                },
            );
            let src = reg(bin(f, BinOp::Sar, to, dst, reg(COUNT)));
            build::push(f, Inst::Store { w, addr, src });
            sum
        }
    }
}

fn write(f: &mut Func, turn: Turn, end: Operand) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let [entry, body, after] = [0; 3].map(|_| build::label(f));
    let [at, sum] = [0; 2].map(|_| build::fresh(f, Class::Int));
    build::start(f, entry);
    build::push(
        f,
        Inst::Move {
            dst: at,
            src: imm(0),
        },
    );
    build::push(
        f,
        Inst::Move {
            dst: sum,
            src: imm(1),
        },
    );
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    let src = reg(work(f, turn, at, sum));
    build::push(f, Inst::Move { dst: sum, src });
    let src = reg(bin(f, BinOp::Add, Size::S64, at, imm(1)));
    build::push(f, Inst::Move { dst: at, src });
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(at), end);
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, body, after);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(sum));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

fn on_lanes(inst: &Inst, wanted: VectorOp, at: Width) -> bool {
    matches!(*inst, Inst::Lanes { op: LaneOp::Vector { op }, w, .. } if op == wanted && w == at)
}

fn packs_bytes(inst: &Inst) -> bool {
    on_lanes(inst, VectorOp::Pack, Width::W8) || on_lanes(inst, VectorOp::Narrow, Width::W8)
}

fn case(t: &mut Tables, name: &str, turn: Turn, end: Operand) {
    write(t.function, turn, end);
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
    let (mut wide, mut packs, mut shifts) = (0, 0, 0);
    for (b, block) in f.blocks[..f.nblocks].iter().enumerate() {
        let first = block.insts.first as usize;
        let lines = &f.insts[first..first + block.insts.len as usize];
        if let Term::Branch { yes, no, .. } = block.term
            && (yes.id as usize == b || no.id as usize == b)
        {
            wide += lines.iter().any(|it| matches!(it, Inst::Lanes { .. })) as u32;
            packs += lines.iter().any(packs_bytes) as u32;
            shifts += lines
                .iter()
                .any(|it| on_lanes(it, VectorOp::Sar, Width::W16)) as u32;
        }
    }
    if let Outcome::Ok = outcome {
        println!("{}: {} wide, {} pack to bytes, {} shift halves", name, wide, packs, shifts);
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "tests of any number of bytes", Turn::AllBelow, reg(END));
        case(t, "tests of 40 bytes", Turn::AllBelow, imm(40));
        case(t, "a test of one bit", Turn::JoinsOdd, reg(END));
        case(t, "one count for all", Turn::Shifts, reg(END));
    }
}
