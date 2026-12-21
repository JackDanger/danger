// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A join that starts by testing what the ways bring against a number, as `cmp(a, b) == Less` does
//! after a tie was broken. Those lines are cut from the rest, and each way gets a copy of them, in
//! which the walk tests the way's own values.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::blocks::row_in;
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, Inst, Operand, Reg, Term, Test};
use mid_flow::graph::EDGES;
use mid_func::operand::{is_imm, reg, same};

/// The most lines that each way copies, and the most rows that are read.
const MAX_LINES: u32 = 7;

const MAX_ROWS: u32 = 64;

const MAX_WAYS: u32 = 6;

/// How many blocks above a way are searched for what it brings.
const MAX_ABOVE: u32 = 2;

fn tests(test: Test, r: Reg) -> bool {
    match test {
        Test::Int { lhs, rhs, .. } => same(lhs, reg(r)) && is_imm(rhs),
        Test::Float { .. } => false,
    }
}

/// What a line does with a value that the ways brought.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    Tests,
    /// It reads it otherwise, or may.
    Reads,
    /// It is cheap, and may be copied.
    Passes,
    Stays,
}

fn use_of(inst: Inst, r: Reg) -> Use {
    let reads = |a: Operand| same(a, reg(r));
    match inst {
        Inst::Set { test, .. } if tests(test, r) => Use::Tests,
        Inst::Select { yes, no, .. } if reads(yes) || reads(no) => Use::Reads,
        Inst::Select { test, .. } if tests(test, r) => Use::Tests,
        Inst::Move { src, .. } | Inst::Store { src, .. } if reads(src) => Use::Reads,
        Inst::Bin { lhs, rhs, .. } if reads(lhs) || reads(rhs) => Use::Reads,
        Inst::Zext { src, .. } | Inst::Sext { src, .. } if src.id == r.id => Use::Reads,
        Inst::Call { .. } => Use::Reads,
        Inst::Bin {
            op: BinOp::Add | BinOp::Xor | BinOp::And,
            ..
        }
        | Inst::Lea { .. } => Use::Passes,
        _ => Use::Stays,
    }
}

/// How many rows lead up to the last test of `r`, if all may be copied and none else reads it.
fn rows_testing(f: &Func, insts: Run, r: Reg) -> u32 {
    let (mut lines, mut found, mut is_open) = (0u32, 0u32, true);
    for k in 0..insts.len {
        let inst = row_in(f, insts, k);
        let how = use_of(inst, r);
        if how == Use::Reads || (how == Use::Tests && !is_open) {
            return 0;
        }
        if let Inst::Nop | Inst::Move { .. } = inst {
            continue;
        }
        lines = lines.saturating_add(1);
        is_open &= how != Use::Stays && lines < MAX_LINES;
        if how == Use::Tests {
            found = k.saturating_add(1);
        }
    }
    found
}

/// What the rows make the operand from: a number, if they pick among numbers.
fn source(f: &Func, insts: Run, of: Operand) -> Operand {
    let mut at = of;
    let mut k = insts.len;
    for counter in 0..insts.len.min(MAX_ROWS) {
        k = k.saturating_sub(1);
        match row_in(f, insts, k) {
            Inst::Move { dst, src } if same(reg(dst), at) => at = src,
            Inst::Select { dst, yes, no, .. } if same(reg(dst), at) => {
                at = if is_imm(yes) { yes } else { no }
            }
            _ => {}
        }
    }
    at
}

/// Whether the way gives the phi register a number, or what it picks among numbers.
fn brings_number(f: &Func, a: &Analyses, from: Label, phi: Reg) -> bool {
    let (mut b, mut at) = (from.id as usize, reg(phi));
    for counter in 0..MAX_ABOVE {
        at = source(f, f.blocks[b % BLOCKS].insts, at);
        b = a.dom.idom[b % BLOCKS].id as usize;
    }
    is_imm(at)
}

fn all_bring(f: &Func, a: &Analyses, b: Label, phi: Reg) -> bool {
    let ways = a.graph.preds[b.id as usize % BLOCKS];
    for k in 0..ways.len {
        let from = a.graph.sources[(ways.first as usize % EDGES + k as usize % EDGES) % EDGES];
        if !brings_number(f, a, from, phi) {
            return false;
        }
    }
    true
}

/// How many rows of the join are to be copied.
fn rows_to_copy(f: &Func, a: &Analyses, b: Label) -> u32 {
    let at = b.id as usize % BLOCKS;
    let (insts, ways) = (f.blocks[at].insts, a.graph.preds[at].len);
    let is_join = 2 <= ways && ways <= MAX_WAYS && !a.loops.is_head[at];
    if !is_join || a.loops.depth[at] == 0 || insts.len > MAX_ROWS {
        return 0;
    }
    for k in 0..insts.len {
        let Inst::Move {
            dst,
            src: Operand::Reg { reg: phi },
        } = row_in(f, insts, k)
        else {
            return 0;
        };
        let rows = rows_testing(f, insts, dst);
        if rows > 0 && all_bring(f, a, b, phi) {
            return rows;
        }
    }
    0
}

/// Whether the block is such lines alone.
pub fn is_head(f: &Func, a: &Analyses, b: Label) -> bool {
    let block = f.blocks[b.id as usize % BLOCKS];
    let rows = rows_to_copy(f, a, b);
    rows > 0 && rows == block.insts.len && matches!(block.term, Term::Jump { .. })
}

/// Says where each such join is to be cut. Returns whether there is one.
pub fn search(f: &Func, a: &Analyses, cuts: &mut [Run; BLOCKS]) -> bool
    requires { Good f.now }
{
    let mut any = false;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let rows = rows_to_copy(f, a, Label { id: b as u32 });
        let len = if rows == 0 { 0 } else { insts.len };
        let first = insts.first.saturating_add(rows);
        cuts[b] = Run { first, len };
        any |= rows > 0;
    }
    any
}
