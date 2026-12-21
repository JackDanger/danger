// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the blocks of loops whose operations on `f32` would gain by running early: an operation
//! that gives the same in each turn, and a short arm of a branch. The walk writes them as lines on
//! lanes, which are never stuck, and the last walk writes them back.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use ids::{ENTRY, Label, Run};
use machine::Float;
use mid::{BLOCKS, Func, INSTS, Inst, REGS, Reg, Term};
use mid_flow::loops::Within;
use mid_func::operand::is_imm;
use support::run;

#[derive(Drop)]
pub struct Tables {
    /// The block that writes the register, or the entry if no turn of a loop changes it.
    pub home: [Label; REGS],
}

/// The operands of an operation on `f32`.
fn single(inst: &Inst) -> Option<(Reg, Reg)> {
    match *inst {
        Inst::FloatBin {
            f: Float::F32,
            lhs,
            rhs,
            ..
        } => Some((lhs, rhs)),
        Inst::FloatNeg {
            f: Float::F32,
            src,
            ..
        } => Some((src, src)),
        _ => None,
    }
}

fn is_number(inst: &Inst) -> bool {
    match *inst {
        Inst::Move { src, .. } => is_imm(src),
        _ => false,
    }
}

fn has_single(f: &Func) -> bool
    requires { Good f.now }
{
    for row in 0..f.ninsts {
        if single(&f.insts[row]).is_some() {
            return true;
        }
    }
    false
}

/// More rows than an arm may have that is to be flattened.
const MAX_ARM: u32 = 8;

/// Whether the block is `merge` or jumps there.
fn leads_to(f: &Func, b: Label, merge: Label) -> bool {
    match f.blocks[b.id as usize % BLOCKS].term {
        Term::Jump { to } => b.id == merge.id || to.id == merge.id,
        _ => b.id == merge.id,
    }
}

fn is_short_arm(f: &Func, a: &Analyses, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let block = &f.blocks[b.id as usize];
    let Term::Jump { to } = block.term else {
        return false;
    };
    if a.loops.depth[b.id as usize] == 0 || block.insts.len > MAX_ARM || a.graph.npreds(b) != 1 {
        return false;
    }
    match f.blocks[a.dom.idom[b.id as usize].id as usize % BLOCKS].term {
        Term::Branch { yes, no, .. } => leads_to(f, yes, to) && leads_to(f, no, to),
        _ => false,
    }
}

impl Tables {
    fn is_outside(&self, a: &Analyses, head: Label, x: Reg) -> bool {
        let home = self.home[x.id as usize % REGS];
        match a.loops.innermost(Label {
            id: home.id % BLOCKS as u32,
        }) {
            Within::None => true,
            Within::Loop { head: own } => own.id != head.id,
        }
    }

    /// Whether the line is an operation on `f32` that gives the same in each turn of its loop.
    fn is_still(&self, a: &Analyses, b: Label, inst: &Inst) -> bool
        requires { b.id < BLOCKS }
    {
        match (single(inst), a.loops.innermost(b)) {
            (Some((x, y)), Within::Loop { head }) => {
                self.is_outside(a, head, x) && self.is_outside(a, head, y)
            }
            _ => false,
        }
    }

    /// Notes where the line's register is written. Returns whether the line is still.
    fn note(&mut self, a: &Analyses, b: Label, inst: &Inst) -> bool
        requires { b.id < BLOCKS }
    {
        let is_still = self.is_still(a, b, inst);
        if let Written::One { dst } = edit::written_by(inst) {
            let moves_out = is_still || is_number(inst);
            self.home[dst.id as usize % REGS] = if moves_out { ENTRY } else { b };
        }
        is_still
    }

    /// Returns whether the block, whose rows these are, is to be marked.
    fn weigh(&mut self, f: &Func, a: &Analyses, b: Label, rows: Run, is_arm: bool) -> bool
        requires { (b.id < BLOCKS) × (rows.first + rows.len ≤ INSTS) }
    {
        let mut gains = false;
        for row in rows.first..rows.first + rows.len {
            let inst = &f.insts[row as usize];
            gains |= self.note(a, b, inst) || (is_arm && single(inst).is_some());
        }
        gains
    }

    /// Returns whether it marked any block.
    pub fn mark(&mut self, f: &Func, a: &Analyses, marks: &mut [bool; BLOCKS]) -> bool
        requires { Good f.now }
    {
        if !has_single(f) {
            return false;
        }
        for r in 0..f.nregs {
            self.home[r] = ENTRY;
        }
        let mut any = false;
        for b in 0..f.nblocks {
            let (block, rows) = (Label { id: b as u32 }, f.blocks[b].insts);
            let is_arm = is_short_arm(f, a, block);
            if run::within(rows, INSTS) && self.weigh(f, a, block, rows, is_arm) {
                marks[b] = true;
                any = true;
            }
        }
        any
    }
}
