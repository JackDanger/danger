// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines that wait for the arms that read them.

use crate::Run;
use crate::lines::{at, bin, branch, give, load, local, open, store, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const FIELD: i32 = 8;

/// A field is loaded before two tests. One arm of each reads it, and the last way doesn't. With
/// `stores`, a store comes between the load and the tests.
fn field_for_two_arms(f: &mut Func, stores: bool) {
    let entry = open(f, 3);
    let (value, kind, other) = (Reg { id: 0 }, Reg { id: 1 }, Reg { id: 2 });
    let (field, first, second) = (local(f), local(f), local(f));
    let (one, rest, two, none) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    load(f, Width::W64, field, at(value, FIELD));
    if stores {
        store(f, Width::W64, at(other, 0), imm(0));
    }
    branch(f, entry, words(Cond::Eq, kind, imm(1)), one, rest);

    build::start(f, one);
    bin(f, BinOp::Mul, first, reg(field), reg(other));
    store(f, Width::W64, at(value, 0), reg(first));
    give(f, one, reg(first));

    build::start(f, rest);
    branch(f, rest, words(Cond::Eq, other, imm(2)), two, none);

    build::start(f, two);
    bin(f, BinOp::Xor, second, reg(field), reg(kind));
    store(f, Width::W32, at(value, 0), reg(second));
    give(f, two, reg(second));

    build::start(f, none);
    give(f, none, imm(0));
}

/// How many rows of the entry load, and how many of the other blocks.
fn loads_by_place(f: &Func) -> (u32, u32) {
    let mut counts = (0, 0);
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            if let Inst::Load { .. } = f.insts[row as usize] {
                if b == 0 {
                    counts.0 += 1;
                } else {
                    counts.1 += 1;
                }
            }
        }
    }
    counts
}

pub fn fields_in_arms(r: &mut Run) {
    field_for_two_arms(&mut r.f, false);
    assert!(loads_by_place(r.simplified(false)) == (0, 2));
    field_for_two_arms(&mut r.f, true);
    assert!(loads_by_place(r.simplified(false)) == (1, 0));
}
