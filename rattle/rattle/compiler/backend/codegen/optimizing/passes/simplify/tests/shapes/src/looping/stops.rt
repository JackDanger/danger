// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that copy a byte a turn, and end where the counter meets a number.

use crate::Run;
use crate::lines::{bin, branch, copies, done, jump, load, local, open, set, store, stores, words};
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

fn item(base: Reg, index: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X1,
        },
        disp: 0,
    }
}

/// Copies from `start` on in steps of `by`, until the counter is 4.
fn copying(f: &mut Func, start: u64, by: u64) {
    let entry = open(f, 2);
    let (i, byte) = (local(f), local(f));
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(start));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ne, i, imm(4)), body, exit);
    build::start(f, body);
    load(f, Width::W8, byte, item(FROM, i));
    store(f, Width::W8, item(TO, i), reg(byte));
    bin(f, BinOp::Add, i, reg(i), imm(by));
    jump(f, body, head);
    build::start(f, exit);
    done(f, exit);
}

/// One copy takes the bytes, and one store is left for ranges that meet. A counter that steps over
/// bytes, or starts past the number, is no such copy.
pub fn cases(r: &mut Run) {
    for (start, by, is_copy) in [(0, 1, true), (0, 2, false), (5, 1, false)] {
        copying(&mut r.f, start, by);
        let f = r.simplified(true);
        let whole = copies(f) + stores(f, Width::W32);
        assert!((whole == 1 && stores(f, Width::W8) == 1) == is_copy);
    }
}
