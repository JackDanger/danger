// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A counter that each way round a loop steps by itself takes its step once, above the ways. The
//! next walk finds that they hand on one value, and so that copies of the turn count alike.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{in_order, input_from, rows_of};
use crate::edit;
use crate::motion::hoist::writes_phi;
use crate::ssa::roles::Roles;
use crate::unroll::counted::Tables;
use crate::unroll::measure::{def, note_writers};
use ids::{Label, Run};
use mid::{BinOp, Func, Inst, Operand, REGS, Reg};
use mid_func::build;
use mid_func::operand::{reg, same};

/// The most steps that rise in a function.
const STEPS: usize = 16;

/// How many blocks up a step may rise.
const MAX_RISE: usize = 8;

/// The line at `row` adds `by` to a counter.
#[derive(Clone, Copy)]
struct Step {
    row: u32,
    line: Inst,
    by: u64,
}

/// The step goes to the end of `to`.
#[derive(Clone, Copy)]
struct Rise {
    step: Step,
    to: Label,
}

#[derive(Drop)]
pub struct Plan {
    all: [Option<Rise>; STEPS],
}

/// The line of the block that adds a number to `read` for the phi register.
fn step_in(f: &Func, t: &Tables, b: Label, phi: Reg, read: Reg) -> Option<Step>
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let Operand::Reg { reg: sum } = input_from(f, b, phi)? else {
        return None;
    };
    let line = def(f, t, sum);
    let Inst::Bin {
        op: BinOp::Add,
        lhs,
        rhs: Operand::Imm { bits: by },
        ..
    } = line
    else {
        return None;
    };
    let (rows, row) = (rows_of(f, b), t.writer[sum.id as usize % REGS]);
    let is_here = rows.first <= row && row - rows.first < rows.len;
    (is_here && same(lhs, reg(read))).then_some(Step { row, line, by })
}

/// The nearest block from `b` up that is above `other` too, if it is near.
fn above_both(_f: &Func, a: &Analyses, b: Label, other: Label) -> Option<Label>
    requires { Analyzed a.now _f.now × InOrder a.now.graph other.id }
{
    let mut at = b;
    for counter in 0..MAX_RISE {
        if !in_order(&a.graph, at) {
            return None;
        }
        if a.dom.dominates(at, other) {
            return Some(at);
        }
        at = a.dom.idom[at.id as usize];
    }
    None
}

/// The step of the phi that `read` takes, if two or more ways round each make it.
fn rise_of(f: &Func, a: &Analyses, t: &Tables, head: Label, phi: Reg, read: Reg) -> Option<Rise>
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph head.id }
{
    let mut first: Option<Step> = None;
    let (mut to, mut home) = (head, head);
    for k in 0..a.graph.npreds(head) {
        let from = a.graph.pred(head, k);
        if in_order(&a.graph, from) && a.dom.dominates(head, from) {
            let step = step_in(f, t, from, phi, read)?;
            if let Some(other) = first {
                if other.by != step.by {
                    return None;
                }
                to = above_both(f, a, to, from)?;
            } else {
                first = Some(step);
                (to, home) = (from, from);
            }
        }
    }
    let step = first?;
    let is_above = to.id != home.id && to.id != head.id && in_order(&a.graph, to);
    (is_above && a.loops.is_in(head, to)).then_some(Rise { step, to })
}

fn ways_round(_f: &Func, a: &Analyses, head: Label) -> u32
    requires { Analyzed a.now _f.now × InOrder a.now.graph head.id }
{
    let mut count = 0u32;
    for k in 0..a.graph.npreds(head) {
        let from = a.graph.pred(head, k);
        count = count.saturating_add(a.dom.dominates(head, from) as u32);
    }
    count
}

pub fn search(f: &Func, a: &Analyses, t: &mut Tables) -> Option<Plan>
    requires { Good f.now × Analyzed a.now f.now }
{
    let mut plan = Plan { all: [None; STEPS] };
    let (mut len, mut has_writers) = (0, false);
    for i in 0..a.graph.norder {
        let head = a.graph.order[i];
        if ways_round(f, a, head) < 2 {
            continue;
        }
        if !has_writers {
            note_writers(f, t);
            has_writers = true;
        }
        let rows = rows_of(f, head);
        for row in rows.first..rows.first + rows.len {
            let line = f.insts[row as usize];
            if let Inst::Move {
                dst,
                src: Operand::Reg { reg: phi },
            } = line
            {
                if len < STEPS {
                    plan.all[len] = rise_of(f, a, t, head, phi, dst);
                    len += plan.all[len].is_some() as usize;
                }
            }
        }
    }
    plan.all[0].is_some().then_some(plan)
}

impl Plan {
    fn moves(&self, row: u32) -> bool {
        for k in 0..STEPS {
            if matches!(self.all[k], Some(rise) if rise.step.row == row) {
                return true;
            }
        }
        false
    }

    fn push_risen(&self, out: &mut Func, b: Label)
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        for k in 0..STEPS {
            if let Some(rise) = self.all[k] {
                if rise.to.id == b.id {
                    build::push(out, rise.step.line);
                }
            }
        }
    }

    fn copy_staying(&self, f: &Func, out: &mut Func, insts: Run)
        requires { Good f.now × Within_ insts f.now.ninsts × Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        for first in insts.first..insts.first + insts.len {
            if !self.moves(first) {
                edit::copy_insts(f, out, Run { first, len: 1 });
            }
        }
    }

    /// The steps go before the writes of phi registers, which end the block.
    fn copy_block(&self, f: &Func, out: &mut Func, roles: &Roles, b: Label)
        requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) }
        ensures { Sized out.new }
    {
        build::start(out, b);
        let insts = f.blocks[b.id as usize].insts;
        let mut len = 0;
        while len < insts.len && !writes_phi(roles, &f.insts[(insts.first + len) as usize]) {
            len += 1;
        }
        let first = insts.first;
        self.copy_staying(f, out, Run { first, len });
        self.push_risen(out, b);
        let rest = Run {
            first: first + len,
            len: insts.len - len,
        };
        edit::copy_insts(f, out, rest);
        let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
        build::end(out, b, term);
    }

    /// Writes the function to `out` with the steps in their places.
    pub fn write(&self, f: &Func, out: &mut Func, roles: &Roles)
        requires { Good f.now × Sized out.old }
        ensures { Sized out.new }
    {
        edit::begin(f, out);
        edit::name_blocks(f, out);
        for b in 0..f.nblocks {
            self.copy_block(f, out, roles, Label { id: b as u32 });
        }
    }
}
