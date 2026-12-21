// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that are put together from the bytes of vectors, in Mid written by hand.

use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Func, Index, Inst, LaneOp, Operand, Reg, Term, VectorOp};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const WORDS: usize = 6;

fn at(word: usize) -> Addr {
    Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::None,
        disp: 8 * word as i32,
    }
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs, s) = (build::fresh(f, Class::Int), reg(lhs), Size::S64);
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

fn moved(f: &mut Func, class: Class, src: Reg) -> Reg {
    let dst = build::fresh(f, class);
    build::push(f, Inst::Move { dst, src: reg(src) });
    dst
}

fn doubled(f: &mut Func, word: Reg) -> Reg {
    let (dst, op) = (
        build::fresh(f, Class::Float),
        LaneOp::Each { op: BinOp::Add },
    );
    let (w, lhs, rhs) = (Width::W8, reg(word), reg(word));
    let line = Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    dst
}

/// The word whose bytes start at these bits of all the words.
fn gathered(f: &mut Func, words: &[Reg; WORDS], bits: &[u64]) -> Reg {
    let mut all = None;
    for (k, from) in bits.iter().enumerate() {
        let src = bin(f, BinOp::Shr, words[*from as usize / 64], imm(from % 64));
        let (from, dst) = (Width::W8, build::fresh(f, Class::Int));
        build::push(f, Inst::Zext { from, dst, src });
        let part = bin(f, BinOp::Shl, dst, imm(8 * k as u64));
        all = Some(all.map_or(part, |it| bin(f, BinOp::Or, it, reg(part))));
    }
    all.unwrap_or(ITEMS)
}

fn write(f: &mut Func, bits: &[u64; 16]) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = support::run::from(0, 1);
    let entry = build::label(f);
    build::start(f, entry);
    let mut words = [ITEMS; WORDS];
    for (k, word) in words.iter_mut().enumerate() {
        let (w, dst, addr) = (Width::W64, build::fresh(f, Class::Float), at(k));
        build::push(f, Inst::Load { w, dst, addr });
        *word = dst;
    }
    let words = words.map(|it| doubled(f, it));
    let words = words.map(|it| moved(f, Class::Int, it));
    let made = [
        gathered(f, &words, &bits[..8]),
        gathered(f, &words, &bits[8..]),
    ];
    let made = made.map(|it| moved(f, Class::Float, it));
    let made = made.map(|it| doubled(f, it));
    for (k, word) in made.iter().enumerate() {
        let (w, addr, src) = (Width::W64, at(k), reg(*word));
        build::push(f, Inst::Store { w, addr, src });
    }
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, entry, Term::Return { values });
}

fn name_of(inst: &Inst) -> Option<&'static str> {
    match *inst {
        Inst::Lanes { op, .. } => match op {
            LaneOp::Vector {
                op: VectorOp::ZipLow | VectorOp::ZipHigh,
            } => Some("zip"),
            LaneOp::Slide { .. } => Some("slide"),
            LaneOp::Pick { .. } => Some("pick"),
            LaneOp::Lookup { .. } => Some("look-up"),
            _ => None,
        },
        Inst::Bin { op: BinOp::Or, .. } => Some("or"),
        _ => None,
    }
}

fn case(t: &mut Tables, name: &str, bits: [u64; 16]) {
    write(t.function, &bits);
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
    let mut names: Vec<&str> = f.insts[..f.ninsts].iter().filter_map(name_of).collect();
    names.dedup();
    if let Outcome::Ok = outcome {
        println!("{}: {}", name, names.join(" "));
    }
}

fn bytes(place: fn(u64) -> u64) -> [u64; 16] {
    let mut bits = [0; 16];
    for (k, it) in bits.iter_mut().enumerate() {
        *it = 8 * place(k as u64);
    }
    bits
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "bytes in turn", bytes(|k| k % 2 * 16 + k / 2));
        case(t, "three bytes on", bytes(|k| k + 3));
        case(t, "even halves", bytes(|k| k / 4 * 8 + k % 4));
        case(t, "backward", bytes(|k| 15 - k));
        case(t, "even bytes", bytes(|k| 2 * k));
        case(t, "a byte of a fifth word", bytes(|k| 2 * k + k / 15 * 8));
        let mut aslant = bytes(|k| 15 - k);
        (aslant[3], aslant[11]) = (aslant[3] + 4, aslant[11] + 4);
        case(t, "a byte four bits off", aslant);
    }
}
