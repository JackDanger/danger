// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pair of bytes that is stored to the function's area as one word, and read by a loop.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, loads, local, open, set, store, words};
use machine::Width;
use mid::{Addr, Base, BinOp, Cond, Func, Index, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const LOW: Reg = Reg { id: 2 };

fn in_area(disp: i32) -> Addr {
    Addr {
        base: Base::Area,
        index: Index::None,
        disp,
    }
}

/// Finds the first item that equals a byte of the word, which `op` makes.
fn finds(f: &mut Func, op: BinOp, byte: i32) {
    let entry = open(f, 3);
    f.area = 16;
    let (word, place, item, key) = (local(f), local(f), local(f), local(f));
    let (head, next, out) = (build::label(f), build::label(f), build::label(f));
    bin(f, BinOp::And, word, reg(LOW), imm(0xff));
    bin(f, op, word, reg(word), imm(0x200));
    store(f, Width::W16, in_area(0), reg(word));
    set(f, place, reg(ITEMS));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W32, item, at(place, 0));
    load(f, Width::W8, key, in_area(byte));
    branch(f, head, words(Cond::Eq, item, reg(key)), out, next);
    build::start(f, next);
    bin(f, BinOp::Add, place, reg(place), imm(4));
    branch(f, next, words(Cond::Ult, place, reg(END)), head, out);
    build::start(f, out);
    give(f, out, reg(place));
}

/// The parts of a packed word are at hand, and those of a difference are loaded.
pub fn cases(r: &mut Run) {
    for byte in [0, 1] {
        finds(&mut r.f, BinOp::Or, byte);
        assert!(loads(r.simplified(false), Width::W8).0 == 0);
    }
    finds(&mut r.f, BinOp::Sub, 1);
    assert!(loads(r.simplified(false), Width::W8).0 > 0);
}
