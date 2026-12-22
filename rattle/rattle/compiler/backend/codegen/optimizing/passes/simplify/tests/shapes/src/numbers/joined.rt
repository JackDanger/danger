// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields that are read out of a word which was put together.

use crate::lines::{at, bin, give, load, local, open, store};
use machine::Width;
use mid::{BinOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// How `packed` reads its field again.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Read {
    Masked,
    Extended,
    Loaded,
}

/// A word of three fields, of which the one at byte 2 is read again. With `wide`, the first field
/// may reach into it.
pub fn packed(f: &mut Func, how: Read, wide: bool) {
    let entry = open(f, 1);
    let (a, b, c, word, part) = (local(f), local(f), local(f), local(f), local(f));
    let first = if wide { Width::W32 } else { Width::W16 };
    load(f, first, a, at(PLACE, 0));
    load(f, Width::W8, b, at(PLACE, 8));
    load(f, Width::W32, c, at(PLACE, 16));
    bin(f, BinOp::Shl, b, reg(b), imm(16));
    bin(f, BinOp::Shl, c, reg(c), imm(32));
    bin(f, BinOp::Or, word, reg(a), reg(b));
    bin(f, BinOp::Or, word, reg(word), reg(c));
    bin(f, BinOp::Shr, part, reg(word), imm(16));
    match how {
        Read::Masked => bin(f, BinOp::And, part, reg(part), imm(0xff)),
        Read::Extended => {
            let (from, dst, src) = (Width::W8, part, part);
            build::push(f, Inst::Zext { from, dst, src });
        }
        Read::Loaded => {
            store(f, Width::W64, at(PLACE, 24), reg(word));
            load(f, Width::W8, part, at(PLACE, 26));
        }
    }
    give(f, entry, reg(part));
}
