// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each loop costs, and which row writes each register.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::diamonds::has_slow_float;
use crate::edit;
use crate::edit::Written;
use crate::unroll::counted::Tables;
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, Inst, REGS, Reg, Term, ThreeOp};
use mid_flow::loops::Within;
use mid_func::operand::is_imm;

/// What is counted of a loop.
#[derive(Clone, Copy)]
pub struct Measure {
    pub blocks: u32,
    pub cost: u32,
    pub exits: u32,
    /// The exits that do not end the program.
    pub ways_on: u32,
    /// A line masks a word by another, as where an index wraps round a table.
    pub masks: bool,
    pub holds_loop: bool,
    /// A line divides floats, or takes a root or rounds.
    pub slow_float: bool,
}

pub const EMPTY: Measure = Measure {
    blocks: 0,
    cost: 0,
    exits: 0,
    ways_on: 0,
    masks: false,
    holds_loop: false,
    slow_float: false,
};

/// A cost past every limit.
const TOO_HIGH: u32 = 1000;

pub fn capped(a: u32, b: u32) -> u32 {
    if a < TOO_HIGH && b < TOO_HIGH {
        a + b
    } else {
        TOO_HIGH
    }
}

impl Measure {
    fn with(self, more: Measure) -> Measure {
        Measure {
            blocks: capped(self.blocks, more.blocks),
            cost: capped(self.cost, more.cost),
            exits: capped(self.exits, more.exits),
            ways_on: capped(self.ways_on, more.ways_on),
            masks: self.masks || more.masks,
            holds_loop: self.holds_loop,
            slow_float: self.slow_float || more.slow_float,
        }
    }
}

/// A copy of more bytes than this becomes many lines: one for each word where its length is a
/// number, up to the longest that is counted, and else a way for each class of lengths.
const SHORT_COPY: u32 = 64;

const LONGEST_COUNTED: u32 = 400;

const LONG_BULK_COST: u32 = 60;

/// A line's cost, in rough units of one simple instruction. A call costs past every limit, so a
/// loop that reaches one is not unrolled by its counter.
pub fn cost_of(inst: &Inst) -> u32 {
    match *inst {
        Inst::Nop
        | Inst::Move { .. }
        | Inst::Havoc { .. }
        | Inst::AssumeFits { .. }
        | Inst::AssumeIs { .. } => 0,
        Inst::Call { .. } => TOO_HIGH,
        Inst::Div { rhs, .. } => { if is_imm(rhs) { 4 } else { 8 } }
        Inst::Copy { len, .. } if len > SHORT_COPY => len.min(LONGEST_COUNTED) / 8,
        Inst::Bulk { within, .. } if within.most > SHORT_COPY as u64 => LONG_BULK_COST,
        Inst::Copy { .. }
        | Inst::Bulk { .. }
        | Inst::Three {
            op: ThreeOp::Divide { .. },
            ..
        } => 8,
        Inst::Bin { .. }
        | Inst::Un { .. }
        | Inst::Zext { .. }
        | Inst::Sext { .. }
        | Inst::Set { .. }
        | Inst::Select { .. }
        | Inst::Lea { .. }
        | Inst::Load { .. }
        | Inst::Store { .. }
        | Inst::FloatBin { .. }
        | Inst::Three { .. }
        | Inst::FloatNeg { .. }
        | Inst::IntToFloat { .. }
        | Inst::FloatToInt { .. }
        | Inst::FloatToFloat { .. }
        | Inst::Lanes { .. }
        | Inst::Block { .. }
        | Inst::Address { .. } => 1,
    }
}

fn is_mask(inst: &Inst) -> bool {
    match *inst {
        Inst::Bin {
            op: BinOp::And,
            rhs,
            ..
        } => !is_imm(rhs),
        _ => false,
    }
}

fn is_stuck(f: &Func, b: Label) -> bool
    requires { Sized f.now × (b.id < BLOCKS) }
{
    let block = &f.blocks[b.id as usize];
    if let Term::Stuck = block.term {
        block.insts.len == 0
    } else {
        false
    }
}

/// Whether the edge leaves the loop for code that goes on.
pub fn leaves(f: &Func, a: &Analyses, head: Label, to: Label) -> bool
    requires { Sized f.now }
    ensures { T result → to.id < BLOCKS }
{
    if to.id as usize >= BLOCKS {
        return false;
    }
    !a.loops.is_in(head, to) && !is_stuck(f, to)
}

/// Whether the edge leaves the loop for a block that has a way out.
fn goes_on(f: &Func, a: &Analyses, head: Label, to: Label) -> bool
    requires { Sized f.now }
{
    leaves(f, a, head, to) && !matches!(f.blocks[to.id as usize].term, Term::Stuck)
}

pub fn measure_block(f: &Func, a: &Analyses, head: Label, b: Label) -> Measure
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let block = &f.blocks[b.id as usize];
    let mut cost = 0;
    let mut masks = false;
    for k in 0..block.insts.len {
        let inst = &f.insts[(block.insts.first + k) as usize];
        cost = capped(cost, cost_of(inst));
        masks = masks || is_mask(inst);
    }
    let mut exits = 0;
    let mut ways_on = 0;
    match block.term {
        Term::Jump { .. } | Term::Stuck | Term::Return { .. } => {}
        Term::Switch { .. } => cost = TOO_HIGH,
        Term::Branch { yes, no, .. } => {
            cost = capped(cost, 2);
            if leaves(f, a, head, yes) || leaves(f, a, head, no) {
                exits = 1;
            }
            if goes_on(f, a, head, yes) || goes_on(f, a, head, no) {
                ways_on = 1;
            }
        }
    }
    Measure {
        blocks: 1,
        cost,
        exits,
        ways_on,
        masks,
        holds_loop: false,
        slow_float: has_slow_float(f, block.insts),
    }
}

/// Sums the blocks of each loop. A loop with another inside it costs too much, and only
/// `triangles` prices it otherwise.
pub fn measure_loops(f: &Func, a: &Analyses, t: &mut Tables)
    requires { Good f.now × Analyzed a.now f.now }
{
    for i in 0..a.graph.norder {
        t.measures[a.graph.order[i].id as usize] = EMPTY;
    }
    for i in 0..a.graph.norder {
        let b = a.graph.order[i];
        let Within::Loop { head } = a.loops.innermost(b) else {
            continue;
        };
        if head.id as usize >= BLOCKS {
            continue;
        }
        if head.id == b.id {
            let above = a.dom.idom[b.id as usize];
            if above.id as usize >= BLOCKS {
                continue;
            }
            if let Within::Loop { head: outer } = a.loops.innermost(above) {
                if (outer.id as usize) < BLOCKS {
                    t.measures[outer.id as usize].cost = TOO_HIGH;
                    t.measures[outer.id as usize].holds_loop = true;
                }
            }
        }
        let more = measure_block(f, a, head, b);
        t.measures[head.id as usize] = t.measures[head.id as usize].with(more);
    }
}

pub fn note_writers(f: &Func, t: &mut Tables)
    requires { Sized f.now }
{
    for row in 0..f.ninsts {
        if let Written::One { dst } = edit::written_by(&f.insts[row]) {
            if (dst.id as usize) < REGS {
                t.writer[dst.id as usize] = row as u32;
            }
        }
    }
}

/// The instruction that writes the register, or `Nop`.
pub fn def(f: &Func, t: &Tables, r: Reg) -> Inst
    requires { Sized f.now }
{
    if r.id as usize >= REGS {
        return Inst::Nop;
    }
    let row = t.writer[r.id as usize] as usize;
    if row < f.ninsts {
        if let Written::One { dst } = edit::written_by(&f.insts[row]) {
            if dst.id == r.id {
                return f.insts[row];
            }
        }
    }
    Inst::Nop
}

pub fn is_written_in(f: &Func, t: &Tables, blocks: Run, r: Reg) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    if r.id as usize >= REGS {
        return false;
    }
    if let Inst::Nop = def(f, t, r) {
        return false;
    }
    let row = t.writer[r.id as usize];
    for k in 0..blocks.len {
        let insts = f.blocks[t.members[(blocks.first + k) as usize].id as usize].insts;
        if insts.first <= row && row < insts.first + insts.len {
            return true;
        }
    }
    false
}
