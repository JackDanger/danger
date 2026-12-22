// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bytes of a loaded word, cut out first and then stored one by one.

use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, open, store, stores, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

/// Stores the bytes `step` apart, and with `repeats` again until the word is 0.
fn stores_bytes(f: &mut Func, step: i32, repeats: bool) {
    let entry = open(f, 2);
    let (turn, after) = (build::label(f), build::label(f));
    jump(f, entry, turn);
    build::start(f, turn);
    let word = local(f);
    load(f, Width::W64, word, at(FROM, 0));
    let mut bytes = [word; 8];
    for k in 1..8 {
        bytes[k] = local(f);
        bin(f, BinOp::Shr, bytes[k], reg(word), imm(k as u64 * 8));
    }
    for k in 0..8 {
        store(f, Width::W8, at(TO, k as i32 * step), reg(bytes[k]));
    }
    if repeats {
        branch(f, turn, words(Cond::Ne, word, imm(0)), turn, after);
    } else {
        jump(f, turn, after);
    }
    build::start(f, after);
    done(f, after);
}

/// Adjacent bytes are one store, and bytes with gaps stay.
pub fn cases(r: &mut Run) {
    for repeats in [false, true] {
        stores_bytes(&mut r.f, 1, repeats);
        let f = r.simplified(false);
        assert!(stores(f, Width::W64) == 1 && stores(f, Width::W8) == 0);
        stores_bytes(&mut r.f, 2, repeats);
        assert!(stores(r.simplified(false), Width::W8) == 8);
    }
}
