// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A row of words that is copied into the function's area and read there.

use crate::Run;
use crate::lines::{at, bin, copies, copy, give, load, local, open, set};
use machine::Width;
use mid::{Addr, Base, BinOp, Func, Index, Reg};
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

fn in_area(disp: i32) -> Addr {
    Addr {
        base: Base::Area,
        index: Index::None,
        disp,
    }
}

/// Copies five words, and sums the first `read` of them.
fn sums_copy(f: &mut Func, read: i32) {
    let entry = open(f, 1);
    f.area = 40;
    let (sum, word) = (local(f), local(f));
    copy(f, in_area(0), at(PLACE, 0), 40);
    set(f, sum, imm(0));
    for k in 0..read {
        load(f, Width::W64, word, in_area(8 * k));
        bin(f, BinOp::Add, sum, reg(sum), reg(word));
    }
    give(f, entry, reg(sum));
}

/// The copy goes by words where most of them are read.
pub fn cases(r: &mut Run) {
    sums_copy(&mut r.f, 3);
    assert!(copies(r.simplified(false)) == 0);
    sums_copy(&mut r.f, 2);
    assert!(copies(r.simplified(false)) == 1);
}
