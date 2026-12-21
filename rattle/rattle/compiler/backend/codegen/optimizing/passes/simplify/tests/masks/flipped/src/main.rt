// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two words with flipped bits, one shifted past the other, in Mid written by hand.

use ids::Class;
use machine::Size;
use mid::{BinOp, Func, Inst, Operand, Reg, Term, UnOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

/// So many top bits of a parameter, with these of them flipped.
#[derive(Clone, Copy)]
struct Part {
    bits: u64,
    flips: u64,
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs) = (Size::S64, reg(lhs));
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

fn flipped(f: &mut Func, param: u32, part: Part) -> Reg {
    let word = bin(f, BinOp::Shr, Reg { id: param }, imm(64 - part.bits));
    bin(f, BinOp::Xor, word, imm(part.flips))
}

fn joined(f: &mut Func, low: Part, high: Part, count: u64) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let (below, above) = (flipped(f, 0, low), flipped(f, 1, high));
    let moved = bin(f, BinOp::Shl, above, imm(count));
    let all = bin(f, BinOp::Or, below, reg(moved));
    let first = f.noperands;
    build::push_operand(f, reg(all));
    let values = support::run::from(first, first + 1);
    build::end(f, entry, Term::Return { values });
}

/// How many lines flip bits once the function is simplified, if every step passed its check.
fn flips(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: false,
        vectorizes: false,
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
        lanes::NONE,
    );
    let f = &*t.function;
    let mut count = 0;
    for row in 0..f.ninsts {
        count += matches!(
            f.insts[row],
            Inst::Bin { op: BinOp::Xor, .. } | Inst::Un { op: UnOp::Not, .. }
        ) as u32;
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, low: (u64, u64), high: (u64, u64), count: u64, wanted: u32) {
    let part = |(bits, flips)| Part { bits, flips };
    joined(t.function, part(low), part(high), count);
    let holds = flips(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        let (half, whole) = ((16, 0xffff), (32, 0xffff_ffff));
        case(t, "two of 16 bits", half, half, 16, 1);
        case(t, "two of 32 bits", whole, whole, 32, 1);
        case(t, "some of the bits", (8, 0x41), (20, 0x8_0001), 12, 1);
        case(t, "a word past the count stays", (17, 0xffff), half, 16, 2);
        case(
            t,
            "a flip past the count stays",
            (16, 0x1_ffff),
            half,
            16,
            2,
        );
        case(t, "a count of 33 stays", half, half, 33, 2);
        case(t, "33 bits above stay", half, (33, 0xffff), 16, 2);
    }
}
