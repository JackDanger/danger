// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers that a loop carries and cuts in each turn, in Mid written by hand, and the near misses
//! that keep their cuts.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const GIVEN: Reg = Reg { id: 2 };

#[derive(Clone, Copy, PartialEq, Eq)]
enum Turn {
    /// Adds each byte to a sum of 8 bits.
    Sums,
    /// Flips bits of each byte by a key of 8 bits that steps.
    Keys,
    /// The same from a key whose upper bits are unknown.
    LooseKeys,
    /// Halves the sum before it adds, so that its upper bits count.
    Halves,
    /// Reads the sum before it is cut.
    ReadsCarry,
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

fn cut(f: &mut Func, src: Reg) -> Reg {
    let (from, dst) = (Width::W8, build::fresh(f, Class::Int));
    build::push(f, Inst::Zext { from, dst, src });
    dst
}

/// Writes the turn's work, and returns the number's next value.
fn work(f: &mut Func, turn: Turn, at: Reg, number: Reg) -> Reg {
    let (base, scale) = (Base::Reg { reg: ITEMS }, Scale::X1);
    let (index, disp) = (Index::Scaled { reg: at, scale }, 0);
    let addr = Addr { base, index, disp };
    let (w, s, byte) = (Width::W8, Size::S32, build::fresh(f, Class::Int));
    build::push(f, Inst::Load { w, dst: byte, addr });
    let next = match turn {
        Turn::Sums | Turn::ReadsCarry => bin(f, BinOp::Add, s, number, reg(byte)),
        Turn::Halves => {
            let half = bin(f, BinOp::Shr, s, number, imm(1));
            bin(f, BinOp::Add, s, half, reg(byte))
        }
        Turn::Keys | Turn::LooseKeys => {
            let src = reg(bin(f, BinOp::Xor, s, number, reg(byte)));
            build::push(f, Inst::Store { w, addr, src });
            bin(f, BinOp::Add, s, number, imm(3))
        }
    };
    if turn == Turn::ReadsCarry {
        let src = reg(bin(f, BinOp::Shr, s, next, imm(8)));
        build::push(f, Inst::Store { w, addr, src });
    }
    cut(f, next)
}

fn write(f: &mut Func, turn: Turn) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let [entry, body, after] = [0; 3].map(|_| build::label(f));
    let [at, number] = [0; 2].map(|_| build::fresh(f, Class::Int));
    build::start(f, entry);
    let first = match turn {
        Turn::LooseKeys => GIVEN,
        _ => cut(f, GIVEN),
    };
    let (dst, src) = (number, reg(first));
    build::push(f, Inst::Move { dst, src });
    let (dst, src) = (at, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    let src = reg(work(f, turn, at, number));
    build::push(f, Inst::Move { dst: number, src });
    let src = reg(bin(f, BinOp::Add, Size::S64, at, imm(1)));
    build::push(f, Inst::Move { dst: at, src });
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(at), reg(END));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, body, after);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(number));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, turn: Turn) {
    write(t.function, turn);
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
    let (mut wide, mut cuts) = (0, 0);
    for (b, block) in f.blocks[..f.nblocks].iter().enumerate() {
        let first = block.insts.first as usize;
        let lines = &f.insts[first..first + block.insts.len as usize];
        if let Term::Branch { yes, no, .. } = block.term
            && (yes.id as usize == b || no.id as usize == b)
        {
            wide += lines.iter().any(|it| matches!(it, Inst::Lanes { .. })) as u32;
            cuts += lines.iter().any(|it| matches!(it, Inst::Zext { .. })) as u32;
        }
    }
    if let Outcome::Ok = outcome {
        println!("{}: {} wide, {} that cut", name, wide, cuts);
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a sum of bytes", Turn::Sums);
        case(t, "a key that steps", Turn::Keys);
        case(t, "a key that may not fit", Turn::LooseKeys);
        case(t, "a sum that is halved", Turn::Halves);
        case(t, "a sum whose carry is read", Turn::ReadsCarry);
    }
}
