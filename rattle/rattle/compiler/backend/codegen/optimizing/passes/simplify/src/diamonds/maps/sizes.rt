// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that keeps the greatest size of some floats. The walk makes it a choice of words.

use ids::Label;
use mid::{BLOCKS, BinOp, FloatCond, Func, INSTS, Inst, Operand, Term, Test};
use mid_flow::graph::{EDGES, Graph};
use mid_func::operand::{imm, is_imm, reg, same};

/// Whether the mask may leave all but the top bit. That of 64 bits is held in a register.
fn takes_sign(mask: Operand) -> bool {
    !is_imm(mask) || same(mask, imm(0x7fff_ffff)) || same(mask, imm(i64::MAX as u64))
}

/// Whether the block takes the sign off the float.
fn is_size(f: &Func, b: Label, float: Operand) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    let mut word = float;
    for k in (0..insts.len).rev() {
        let line = f.insts[insts.first.saturating_add(k) as usize % INSTS];
        match line {
            Inst::Move { dst, src } if same(reg(dst), word) => word = src,
            Inst::Bin {
                op: BinOp::And,
                dst,
                rhs,
                ..
            } if same(reg(dst), word) => return takes_sign(rhs),
            _ => {}
        }
    }
    false
}

fn orders_size(f: &Func, b: Label) -> bool {
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Branch { test, .. } = block.term else {
        return false;
    };
    let Test::Float {
        cond: FloatCond::Lt | FloatCond::Le,
        lhs,
        rhs,
        ..
    } = test
    else {
        return false;
    };
    is_size(f, b, reg(lhs)) != is_size(f, b, reg(rhs))
}

/// Whether the block orders a size and another float, or asks for a NaN after a block that does.
pub fn are_compared(f: &Func, g: &Graph, b: Label) -> bool {
    let block = f.blocks[b.id as usize % BLOCKS];
    if let Term::Branch { test, .. } = block.term {
        if let Test::Float {
            cond: FloatCond::Ne,
            ..
        } = test
        {
            let ways = g.preds[b.id as usize % BLOCKS];
            return ways.len == 1 && orders_size(f, g.sources[ways.first as usize % EDGES]);
        }
    }
    orders_size(f, b)
}
