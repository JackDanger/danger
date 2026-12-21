// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that only tries again, as one that draws numbers until one is in range. It seldom takes a
//! second turn, so a bound that it divides out after its first exit is not worth making before it.

ghost { from Rattle.mid.specs.TheConstants use INSTS };

use crate::analyses::Analyses;
use crate::ssa::roles::Roles;
use crate::walk::state::Walk;
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, Operand, REGS, Term};
use mid_flow::loops::Within;
use mid_func::operand::{reg, same};
use support::run;

/// Whether a row of the run reads a phi register into the operand.
fn is_carried(f: &Func, roles: &Roles, insts: Run, read: Operand) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg: from },
        } = inst
        {
            if same(read, reg(dst)) && (from.id as usize) < REGS && roles.is_phi(from) {
                return true;
            }
        }
    }
    false
}

/// Whether the loop's head reads a value that goes by steps, since a row adds a number to it.
fn counts(f: &Func, roles: &Roles, head: Label) -> bool
    requires { f.now.ninsts ≤ INSTS }
{
    let insts = f.blocks[head.id as usize % BLOCKS].insts;
    if !run::within(insts, INSTS) {
        return true;
    }
    for row in 0..f.ninsts {
        let inst = f.insts[row];
        if let Inst::Bin {
            op: BinOp::Add,
            lhs,
            rhs: Operand::Imm { .. },
            ..
        } = inst
        {
            if is_carried(f, roles, insts, lhs) {
                return true;
            }
        }
    }
    false
}

/// Whether the edge leaves the loop, for code that goes on.
fn leaves(a: &Analyses, f: &Func, head: Label, to: Label) -> bool {
    let row = to.id as usize % BLOCKS;
    let is_stuck = matches!(f.blocks[row].term, Term::Stuck);
    !is_stuck && a.loops.depth[row] < a.loops.depth[head.id as usize % BLOCKS]
}

/// How many blocks above the division are read.
const MAX_ABOVE: u32 = 16;

fn exits_before(a: &Analyses, f: &Func, head: Label, at: Label) -> bool {
    let mut b = at;
    for counter in 0..MAX_ABOVE {
        if b.id == head.id {
            return false;
        }
        b = a.dom.idom[b.id as usize % BLOCKS];
        if let Term::Branch { yes, no, .. } = f.blocks[b.id as usize % BLOCKS].term {
            if leaves(a, f, head, yes) || leaves(a, f, head, no) {
                return true;
            }
        }
    }
    false
}

/// Whether the dividend too comes from above such a loop, so that no turn hands it to the next.
pub fn is_rare(w: &Walk, dividend: Operand) -> bool {
    let (a, f, at) = (w.analyses, w.f, w.block);
    let Operand::Reg { reg } = dividend else {
        return false;
    };
    let home = w.t.values.home[reg.id as usize % REGS];
    let row = at.id as usize % BLOCKS;
    if a.loops.depth[home.id as usize % BLOCKS] >= a.loops.depth[row] || f.ninsts > INSTS {
        return false;
    }
    match a.loops.innermost(Label { id: row as u32 }) {
        Within::Loop { head } => seldom_comes_to(a, f, w.roles, head, at),
        Within::None => false,
    }
}

fn seldom_comes_to(a: &Analyses, f: &Func, roles: &Roles, head: Label, at: Label) -> bool
    requires { f.now.ninsts ≤ INSTS }
{
    exits_before(a, f, head, at) && !counts(f, roles, head)
}
