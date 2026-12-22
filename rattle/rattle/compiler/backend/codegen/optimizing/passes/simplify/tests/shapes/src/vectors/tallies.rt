// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums of small bytes that are added: the bytes add first and are summed once.

use crate::Run;
use crate::lines::{give, local, open, set};
use machine::Width;
use mid::{BinOp, Func, Inst, LaneOp, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg};

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const LOOKUP_LOW: LaneOp = LaneOp::Lookup { high: false };

const LOOKUP_HIGH: LaneOp = LaneOp::Lookup { high: true };

const JOIN: LaneOp = LaneOp::Each { op: BinOp::Or };

const SUM: LaneOp = LaneOp::Vector {
    op: VectorOp::SumAbs,
};

/// The counts of the bits of 0 to 7, and of 8 to 15.
const COUNTS_LOW: u64 = 0x0302_0201_0201_0100;

const COUNTS_HIGH: u64 = 0x0403_0302_0302_0201;

fn line(f: &mut Func, op: LaneOp, w: Width, dst: Reg, a: Reg, b: Reg) {
    let (lhs, rhs) = (reg(a), reg(b));
    let row = Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    };
    mid_func::build::push(f, row);
}

/// How many lines of the operation the function has, at the width.
fn lines_of(f: &Func, wanted: LaneOp, at: Width) -> u32 {
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Lanes { op, w, .. } = f.insts[row] {
            if w == at && lanes::same(op, wanted) {
                count += 1;
            }
        }
    }
    count
}

fn number(f: &mut Func, bits: u64) -> Reg {
    let word = local(f);
    set(f, word, imm(bits));
    word
}

/// The sum of the bytes of `word`, against `zero`.
fn sum_of(f: &mut Func, word: Reg, zero: Reg) -> Reg {
    let sum = local(f);
    line(f, SUM, Width::W8, sum, word, zero);
    sum
}

/// The sum of the counts of the nibbles that the bytes of register `index` name.
fn count_of(f: &mut Func, index: u32, zero: Reg) -> Reg {
    let (low, high) = (number(f, COUNTS_LOW), number(f, COUNTS_HIGH));
    let a = Reg { id: index };
    let (first, second, both) = (local(f), local(f), local(f));
    line(f, LOOKUP_LOW, Width::W8, first, low, a);
    line(f, LOOKUP_HIGH, Width::W8, second, high, a);
    line(f, JOIN, Width::W8, both, first, second);
    sum_of(f, both, zero)
}

/// `terms` such sums added up, from the word in the last register if `on_word`.
fn counted(f: &mut Func, terms: u32, on_word: bool) {
    let entry = open(f, terms as usize + 1);
    let zero = number(f, 0);
    let mut total = count_of(f, 0, zero);
    if on_word {
        let with_word = local(f);
        line(f, ADD, Width::W64, with_word, Reg { id: terms }, total);
        total = with_word;
    }
    for index in 1..terms {
        let (next, sum) = (count_of(f, index, zero), local(f));
        line(f, ADD, Width::W64, sum, total, next);
        total = sum;
    }
    give(f, entry, reg(total));
}

/// Two sums of look-ups in `table`, or in a word that nothing tells of, against the word `against`.
fn two_sums(f: &mut Func, table: Option<u64>, against: u64) {
    let entry = open(f, 3);
    let (a, b, unknown) = (Reg { id: 0 }, Reg { id: 1 }, Reg { id: 2 });
    let words = match table {
        Some(bits) => number(f, bits),
        None => unknown,
    };
    let zero = number(f, against);
    let (x, y, sum) = (local(f), local(f), local(f));
    line(f, LOOKUP_LOW, Width::W8, x, words, a);
    line(f, LOOKUP_LOW, Width::W8, y, words, b);
    let (first, second) = (sum_of(f, x, zero), sum_of(f, y, zero));
    line(f, ADD, Width::W64, sum, first, second);
    give(f, entry, reg(sum));
}

/// Sums of bytes that a look-up bounds join, and others stay apart.
pub fn joined_sums(r: &mut Run) {
    lanes::add(&mut r.lanes, SUM, Width::W8);
    lanes::add(&mut r.lanes, ADD, Width::W8);
    lanes::add(&mut r.lanes, ADD, Width::W64);
    lanes::add(&mut r.lanes, LOOKUP_LOW, Width::W8);
    lanes::add(&mut r.lanes, LOOKUP_HIGH, Width::W8);
    lanes::add(&mut r.lanes, JOIN, Width::W8);
    for (terms, on_word) in [(2, false), (3, false), (2, true)] {
        counted(&mut r.f, terms, on_word);
        assert!(lines_of(r.simplified(false), SUM, Width::W8) == 1);
    }
    two_sums(&mut r.f, Some(100), 0);
    assert!(lines_of(r.simplified(false), SUM, Width::W8) == 1);
    two_sums(&mut r.f, Some(200), 0);
    assert!(lines_of(r.simplified(false), SUM, Width::W8) == 2);
    two_sums(&mut r.f, None, 0);
    assert!(lines_of(r.simplified(false), SUM, Width::W8) == 2);
    two_sums(&mut r.f, Some(1), 1);
    assert!(lines_of(r.simplified(false), SUM, Width::W8) == 2);
    r.lanes = lanes::NONE;
}
