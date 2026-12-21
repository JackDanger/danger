// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules by which selection picks instructions for whole numbers.

use crate::Rule;
use crate::code::Code;
use wide_low::Inst;
use x64::{AluOp, BitOp, BitsOp, Mem, Op, Rm, ThreeOp};

pub const RULES: [Rule; 13] = [
    (
        "after_compare",
        "the flag is added as a carry",
        |it| it.ops(adds_carry) == 1 && it.ops(sets_flag) == 0,
    ),
    (
        "takes_carry",
        "each flag is added as a carry",
        |it| it.ops(adds_carry) == 2 && it.ops(sets_flag) == 0,
    ),
    (
        "scaled_sum",
        "one `lea` shifts and adds",
        |it| is_only(
            it,
            |op| matches!(op, Op::Lea { src: Mem::Indexed { .. }, .. }),
        ),
    ),
    (
        "and_not",
        "it is one `andn`",
        |it| is_only(it, |op| matches!(op, Op::Three { op: ThreeOp::Andn, .. })),
    ),
    (
        "clear_lowest",
        "it is one `blsr`",
        |it| is_only(it, |op| matches!(op, Op::Bits { op: BitsOp::Blsr, .. })),
    ),
    (
        "keep_lowest",
        "it is one `blsi`",
        |it| is_only(it, |op| matches!(op, Op::Bits { op: BitsOp::Blsi, .. })),
    ),
    (
        "test_mask",
        "the mask is tested in memory",
        |it| it.ops(|op| matches!(op, Op::TestImm { a: Rm::Mem { .. }, .. })) == 1,
    ),
    (
        "test_bit",
        "`bt` finds the bit",
        |it| it.ops(|op| matches!(op, Op::Bit { op: BitOp::Test, .. })) == 1,
    ),
    (
        "order_of_keys",
        "the high words take the borrow of the low ones",
        |it| it.ops(takes_borrow) == 1 && it.ops(sets_flag) == 1,
    ),
    (
        "magnitude",
        "the negation's flags choose",
        |it| it.ops(compares) == 0,
    ),
    (
        "checked_sum",
        "the sum overwrites the term that dies",
        |it| !it.blocks[0]
            .lines
            .iter()
            .any(|line| matches!(line, Inst::Move { .. })),
    ),
    (
        "update",
        "one instruction reads and writes the word",
        |it| is_only(it, |op| matches!(op, Op::AluTo { dst: Rm::Mem { .. }, .. })),
    ),
    (
        "newer_term",
        "the sum overwrites the term that isn't the product",
        keeps_product,
    ),
];

fn is_only(code: &Code, is_wanted: fn(Op) -> bool) -> bool {
    code.ops(is_wanted) == 1 && code.ops(|_| true) == 1
}

fn keeps_product(code: &Code) -> bool {
    let (mut product, mut term) = (None, None);
    for line in &code.blocks[0].lines {
        match *line {
            Inst::Op {
                op: Op::Imul { dst, .. },
            } => product = Some(dst.n),
            Inst::Op {
                op: Op::Alu {
                    op: AluOp::Add,
                    src: Rm::Reg { reg },
                    ..
                },
            } => term = Some(reg.n),
            Inst::Op {
                op: Op::AluTo {
                    op: AluOp::Add,
                    src,
                    ..
                },
            } => term = Some(src.n),
            _ => {}
        }
    }
    product.is_some() && term == product
}

fn adds_carry(op: Op) -> bool {
    matches!(
        op,
        Op::AluTo { op: AluOp::Adc, .. } | Op::AluImm { op: AluOp::Adc, .. }
    )
}

fn takes_borrow(op: Op) -> bool {
    matches!(op, Op::AluTo { op: AluOp::Sbb, .. })
}

fn sets_flag(op: Op) -> bool {
    matches!(op, Op::Set { .. })
}

pub fn compares(op: Op) -> bool {
    matches!(
        op,
        Op::Test { .. } | Op::Alu { op: AluOp::Cmp, .. } | Op::AluImm { op: AluOp::Cmp, .. }
    )
}
