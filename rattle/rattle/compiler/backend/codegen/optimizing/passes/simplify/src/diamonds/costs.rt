// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What it costs to run an arm in any case, and to select its results.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost {
  from Rattle.simplify.specs.Flattening use AllCheap, CostFit, PlainInputs, PlainRow, rows_of
};
ghost { from Rattle.simplify.specs.Checks.Hoisting use Total };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::diamonds::{Diamond, chosen, reads_phi};
use crate::motion::hoist::{may_run_early, writes_phi};
use crate::ssa::roles::Roles;
use ids::{Class, Run};
use machine::FloatUn;
use mid::{FloatOp, Func, Inst, LaneOp, Operand};

/// The most instructions that run speculatively.
pub const MAX_COST: u32 = 4;

/// The most selects that take the branch's place, unless it only swaps values.
pub const MAX_SELECTS: u32 = 3;

/// The most that the arms and the selects may come to together.
pub const MAX_LINES: u32 = 6;

/// A cost above both limits, for what must not be flattened.
const TOO_MUCH: u32 = 1000;

/// Whether the line may run early, and is no division or root of floats, which are slow.
fn is_worth_running(inst: &Inst) -> bool
    ensures { T result → Total inst.now }
{
    match *inst {
        Inst::FloatBin {
            op: FloatOp::Div | FloatOp::Of { op: FloatUn::Sqrt },
            ..
        } => false,
        Inst::Lanes {
            op: LaneOp::Float {
                op: FloatOp::Div | FloatOp::Of { op: FloatUn::Sqrt },
            },
            ..
        } => false,
        _ => may_run_early(inst),
    }
}

/// A division by a number counts as one line, though the last walk makes up to eight of it:
/// threading often copies one into both arms, and one of the two runs in any case.
pub fn cost(f: &Func, roles: &Roles, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { (result ≤ 32 → AllCheap f.now roles.now insts) × (result ≤ 1000 * insts.len) }
{
    let mut cost = 0;
    for k in 0..insts.len {
        let inst = &f.insts[(insts.first + k) as usize];
        match *inst {
            Inst::Nop | Inst::AssumeFits { .. } => {}
            Inst::Move {
                dst,
                src: Operand::Reg { .. },
            } => {
                // Value numbering leaves such a move only to read a phi register or change class.
                cost += if roles.is_phi(dst) { 0 } else { TOO_MUCH };
            }
            _ => {
                if !writes_phi(roles, inst) {
                    cost += if is_worth_running(inst) { 1 } else { TOO_MUCH };
                }
            }
        }
    }
    cost
}

/// What the lines cost in a loop that `vector` may take, where lanes run both arms anyway: each
/// that may run early counts one, a slow one and a move between classes too.
pub fn cost_in_map(f: &Func, roles: &Roles, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
    ensures { (result ≤ 32 → AllCheap f.now roles.now insts) × (result ≤ 1000 * insts.len) }
{
    let mut cost = 0;
    for k in 0..insts.len {
        let inst = &f.insts[(insts.first + k) as usize];
        match *inst {
            Inst::Nop | Inst::AssumeFits { .. } => {}
            Inst::Move { dst, .. } if roles.is_phi(dst) => {}
            Inst::Move { src, .. } => cost += if reads_phi(roles, src) { TOO_MUCH } else { 1 },
            _ => {
                if !writes_phi(roles, inst) {
                    cost += if may_run_early(inst) { 1 } else { TOO_MUCH };
                }
            }
        }
    }
    cost
}

fn is_scalar(class: Class) -> bool {
    match class {
        Class::Int | Class::Float => true,
        Class::Low | Class::High => false,
    }
}

/// What a write of a phi register costs once flattened. These writes then run one after another,
/// so one that reads a phi register could see another's new value, and is `TOO_MUCH`.
fn select_cost(f: &Func, roles: &Roles, write: Inst) -> u32
    requires { CostFit write }
    ensures { (result ≤ 1000) × (result < 1000 → PlainRow roles.now write) }
{
    match write {
        Inst::Select { dst, yes, no, .. } => {
            if is_scalar(f.classes[dst.id as usize])
                && !reads_phi(roles, yes)
                && !reads_phi(roles, no)
            {
                1
            } else {
                TOO_MUCH
            }
        }
        Inst::Move { src, .. } if reads_phi(roles, src) => TOO_MUCH,
        _ => 0,
    }
}

/// The cost of all the phi writes, which counts the selects among them.
pub fn selects(f: &Func, roles: &Roles, d: &Diamond) -> u32
    requires {
        Good f.now × Within_ d.now.yes.inputs f.now.ninsts × Within_ d.now.no.inputs f.now.ninsts
    }
    ensures {
        result ≤ 8
        → PlainInputs roles.now d.now.merge.id
            (rows_of f.now d.now.yes.inputs)
            (rows_of f.now d.now.no.inputs)
    }
{
    let mut count = 0;
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        count += select_cost(f, roles, chosen(f, roles, d, inst));
    }
    count
}
