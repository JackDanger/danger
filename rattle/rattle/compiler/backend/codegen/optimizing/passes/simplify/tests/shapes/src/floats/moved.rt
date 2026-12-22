// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Floats that are parts of a word in a general register.

use crate::Run;
use crate::lines::{at, bin, done, local, open, set, store, stores};
use ids::Class;
use machine::Width;
use mid::{BinOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// Stores the word's halves, the upper one so far after the lower.
fn stores_halves(f: &mut Func, apart: i32) {
    let entry = open(f, 2);
    let (word, low, high) = (Reg { id: 1 }, local(f), local(f));
    let (from, dst, src) = (Width::W32, low, word);
    build::push(f, Inst::Zext { from, dst, src });
    bin(f, BinOp::Shr, high, reg(word), imm(32));
    for (half, disp) in [(low, 0), (high, apart)] {
        let float = build::fresh(f, Class::Float);
        set(f, float, reg(half));
        store(f, Width::W32, at(Reg { id: 0 }, disp), reg(float));
    }
    done(f, entry);
}

pub fn cases(r: &mut Run) {
    stores_halves(&mut r.f, 4);
    assert!(stores(r.simplified(false), Width::W64) == 1);
    stores_halves(&mut r.f, 8);
    assert!(stores(r.simplified(false), Width::W32) == 2);
}
