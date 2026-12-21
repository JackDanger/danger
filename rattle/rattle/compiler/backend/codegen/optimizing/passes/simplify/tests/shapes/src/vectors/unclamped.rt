// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Look-ups by bytes under a mask.

use crate::Run;
use crate::lines::{at, give, load, open, set};
use ids::Class;
use machine::Width;
use mid::{BinOp, Func, Inst, LaneOp, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const CLAMPED: LaneOp = LaneOp::Vector {
    op: VectorOp::AddClamped,
};

const LOW: u64 = 0x0F0F_0F0F_0F0F_0F0F;

const PAST: u64 = 0x7070_7070_7070_7070;

fn line(f: &mut Func, op: LaneOp, w: Width, lhs: Reg, rhs: Reg) -> Reg {
    let (dst, lhs, rhs) = (build::fresh(f, Class::Float), reg(lhs), reg(rhs));
    build::push(
        f,
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        },
    );
    dst
}

fn looks_up(f: &mut Func, mask: u64, added: u64) {
    let entry = open(f, 1);
    let mut words = [Reg { id: 0 }; 4];
    for word in &mut words {
        *word = build::fresh(f, Class::Float);
    }
    let [table, places, masks, past] = words;
    load(f, Width::W64, table, at(Reg { id: 0 }, 0));
    load(f, Width::W64, places, at(Reg { id: 0 }, 32));
    set(f, masks, imm(mask));
    set(f, past, imm(added));
    let kept = line(
        f,
        LaneOp::Each { op: BinOp::And },
        Width::W64,
        places,
        masks,
    );
    let sum = line(f, CLAMPED, Width::W8, kept, past);
    let found = line(f, LaneOp::Lookup { high: false }, Width::W8, table, sum);
    give(f, entry, reg(found));
}

fn keeps_sum(r: &mut Run, mask: u64, added: u64) -> bool {
    looks_up(&mut r.f, mask, added);
    let f = r.simplified(false);
    (0..f.ninsts).any(|row| match f.insts[row] {
        Inst::Lanes { op, .. } => lanes::same(op, CLAMPED),
        _ => false,
    })
}

/// Places below 16 need no sum. It stays where a place may be 16, and where it adds another number.
pub fn cases(r: &mut Run) {
    assert!(!keeps_sum(r, LOW, PAST));
    assert!(!keeps_sum(r, 0x0707_0707_0707_0707, PAST));
    assert!(keeps_sum(r, 0x0F0F_0F1F_0F0F_0F0F, PAST));
    assert!(keeps_sum(r, LOW, 0x7171_7171_7171_7171));
}
